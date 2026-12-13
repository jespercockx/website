# Build, preview, and deploy tasks for jesper.cx.
#
# Run `just` with no arguments to build, or `just --list` to see everything.

set shell := ["bash", "-euo", "pipefail", "-c"]

# Records the files produced by the last build; used to detect and repair a
# _site/ that something else removed (see `build`).
manifest := ".site-manifest"

# ---------------------------------------------------------------------------
# Building

# Builds are incremental: both Agda and Hakyll are cached, so an unchanged
# build is near-instant. Hakyll's store, however, only records *what* has been
# compiled -- not that the output still exists -- so before building we check
# the previous build's manifest and fall back to a full rebuild if any produced
# file is missing from _site/ (for example if something deleted part of it).

# Compile the generator and build the site incrementally.
build:
    #!/usr/bin/env bash
    set -euo pipefail
    cabal build exe:site
    if [ -d _cache ]; then
      stale=0
      if [ ! -s {{manifest}} ]; then
        stale=1
      else
        while IFS= read -r f; do
          [ -n "$f" ] || continue
          if [ ! -e "_site/$f" ]; then stale=1; break; fi
        done < {{manifest}}
      fi
      if [ "$stale" = 1 ]; then
        echo "site: _site is incomplete; rebuilding from scratch" >&2
        rm -rf _cache _site
      fi
    fi
    "$(cabal list-bin exe:site)" build
    ( cd _site && find . -type f -printf '%P\n' | sort ) > {{manifest}}

# Alias for `build`.
b: build

# Rebuild everything from scratch.
rebuild:
    #!/usr/bin/env bash
    set -euo pipefail
    cabal build exe:site
    "$(cabal list-bin exe:site)" rebuild
    ( cd _site && find . -type f -printf '%P\n' | sort ) > {{manifest}}

# Force a full Agda recheck before building.
agda:
    rm -f _agda/.agda-stamp
    just build

# Remove _site/, _cache/, generated Agda output, and the build manifest.
clean:
    -cabal run -v0 exe:site -- clean
    rm -rf _agda _agda.stage _site
    rm -f {{manifest}}

# Install the `site` executable into ~/.cabal/bin.
install:
    cabal install exe:site --overwrite-policy=always

# ---------------------------------------------------------------------------
# Previewing

# Build, then serve _site/ at http://localhost:8000
serve: build
    python3 -m http.server --directory _site 8000

# Build, serve, and rebuild on every change (including Agda sources).
watch:
    #!/usr/bin/env bash
    set -euo pipefail

    port=8000
    port_busy() {
      if command -v ss >/dev/null 2>&1; then
        [ -n "$(ss -H -ltn "sport = :$port" 2>/dev/null)" ]
      elif command -v lsof >/dev/null 2>&1; then
        lsof -iTCP:"$port" -sTCP:LISTEN >/dev/null 2>&1
      else
        return 1
      fi
    }
    if port_busy; then
      echo "error: port $port is already in use; another preview is probably running." >&2
      echo "Stop it, or change 'port' in the justfile." >&2
      exit 1
    fi

    paths=(agda-posts posts pages reviews publications talks templates css)
    paths+=($(compgen -G '*.html' || true))
    paths+=(site.hs Website.cabal)

    just build

    python3 -m http.server --directory _site "$port" >/dev/null 2>&1 &
    server_pid=$!
    trap 'kill "$server_pid" 2>/dev/null || true' EXIT
    trap 'exit' INT TERM

    echo "Serving _site at http://localhost:$port (press Ctrl-C to stop)."

    if command -v inotifywait >/dev/null 2>&1; then
      while inotifywait -q -r -e modify,create,delete,move -- "${paths[@]}" >/dev/null 2>&1; do
        just build || true
      done
    else
      echo "inotifywait not found; polling every 2s (install inotify-tools for instant rebuilds)."
      stamp="$(mktemp)"
      while true; do
        sleep 2
        if [ -n "$(find "${paths[@]}" -type f -newer "$stamp" -print -quit 2>/dev/null)" ]; then
          touch "$stamp"
          just build || true
        fi
      done
    fi

# ---------------------------------------------------------------------------
# Deploying

# Build from scratch and upload the site to the web server.
deploy: rebuild
    ./deploy_website.sh
