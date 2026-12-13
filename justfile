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

    server_pid=
    start_server() {
      python3 -m http.server --directory _site "$port" >/dev/null 2>&1 &
      server_pid=$!
    }

    # SIGKILL, not SIGTERM: a server suspended by Ctrl-Z would hold a pending
    # SIGTERM until resumed, and here we want the port back at once.
    stop_server() {
      if [ -n "${server_pid:-}" ]; then
        kill -KILL "$server_pid" 2>/dev/null || true
        wait "$server_pid" 2>/dev/null || true
        server_pid=
      fi
    }

    # The reload loop runs in its own session/process group so we can tear the
    # whole thing down (the loop, its inotifywait/sleep, any running build) with
    # one kill: a background job ignores SIGINT, so the terminal cannot stop it
    # on our behalf.
    watcher_pid=
    start_watcher() {
      local loop='
        if command -v inotifywait >/dev/null 2>&1; then
          while inotifywait -q -r -e modify,create,delete,move -- "$@" >/dev/null 2>&1; do
            just build || true
          done
        else
          echo "inotifywait not found; polling every 2s (install inotify-tools for instant rebuilds)." >&2
          stamp="$(mktemp)"
          while true; do
            sleep 2
            if [ -n "$(find "$@" -type f -newer "$stamp" -print -quit 2>/dev/null)" ]; then
              touch "$stamp"
              just build || true
            fi
          done
        fi
      '
      if command -v setsid >/dev/null 2>&1; then
        setsid bash -c "$loop" watcher "${paths[@]}" &
      else
        bash -c "$loop" watcher "${paths[@]}" &
      fi
      watcher_pid=$!
    }
    stop_watcher() {
      [ -n "${watcher_pid:-}" ] || return 0
      kill -KILL -- -"$watcher_pid" 2>/dev/null || kill -KILL "$watcher_pid" 2>/dev/null || true
      wait "$watcher_pid" 2>/dev/null || true
      watcher_pid=
    }

    cleanup() { stop_watcher; stop_server; }

    # A signal means the user is deliberately stopping the preview, so exit 0:
    # `just` would otherwise report the recipe as failed (exit code 130/143).
    stop_and_exit() { cleanup; exit 0; }

    # Ctrl-Z stops the whole job, including our parent `just`; resume the group
    # so `just` sees us exit cleanly instead of lingering suspended.
    terminate_on_tstp() {
      cleanup
      kill -CONT 0 2>/dev/null || true
      exit 0
    }

    # However this script ends -- Ctrl-C, Ctrl-Z, a kill, the terminal going
    # away -- nothing must outlive it and keep the port occupied.
    trap cleanup EXIT
    trap stop_and_exit INT
    trap terminate_on_tstp TSTP
    trap stop_and_exit TERM
    trap stop_and_exit HUP
    trap stop_and_exit QUIT

    if port_busy; then
      echo "error: port $port is already in use; another preview is probably running." >&2
      echo "Stop it, or change 'port' in the justfile." >&2
      exit 1
    fi

    paths=(agda-posts posts pages reviews publications talks templates css)
    paths+=($(compgen -G '*.html' || true))
    paths+=(site.hs Website.cabal)

    just build

    start_server
    echo "Serving _site at http://localhost:$port (press Ctrl-C or Ctrl-Z to stop)."

    start_watcher
    # `wait` returns as soon as a signal arrives; a foreground command would
    # instead defer the traps until it finishes, which never happens while it is
    # stopped.
    while kill -0 "$watcher_pid" 2>/dev/null; do
      wait "$watcher_pid" || true
    done

# ---------------------------------------------------------------------------
# Deploying

# Build from scratch and upload the site to the web server.
deploy: rebuild
    ./deploy_website.sh
