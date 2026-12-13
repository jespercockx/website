# Build, preview, and deploy tasks for jesper.sikanda.be.
#
# Run `just` with no arguments to build, or `just --list` to see everything.

set shell := ["bash", "-euo", "pipefail", "-c"]

# Source paths that `watch` should react to.
watch_paths := "agda-posts posts pages reviews publications talks templates css site.hs Website.cabal"

# ---------------------------------------------------------------------------
# Building

# Compile the generator and build a complete _site/ from scratch.
#
# This cleans first on purpose: Hakyll's store only records what has been
# compiled, so if files ever disappear from _site/ (e.g. an external sync tool
# removing them) an incremental build will silently not recreate them. A full
# build costs only a couple of seconds because the expensive Agda step is
# cached separately.
build:
    cabal build exe:site
    "$(cabal list-bin exe:site)" rebuild

# Alias for `build`.
b: build

# Force a full Agda recheck before building.
agda:
    rm -f _agda/.agda-stamp
    just build

# Remove _site/, _cache/, and all generated Agda output.
clean:
    -cabal run -v0 exe:site -- clean
    rm -rf _agda _agda.stage _site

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

# Build and upload the site to the web server.
deploy: build
    ./deploy_website.sh
