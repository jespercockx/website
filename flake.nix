{
  description = "Build and preview Jesper Cockx's website (Hakyll + Agda)";

  inputs = {
    # Matches the nixpkgs pin used by the Agda checkout in ~/agda.
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-25.11";
  };

  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" "x86_64-darwin" ];

      perSystem = system:
        let
          pkgs = import nixpkgs { inherit system; };
          inherit (pkgs) lib;

          # The site's literate Agda posts import only the standard library and
          # agda2hs, and both are already packaged in the nixpkgs Agda package
          # set (see the "Agda" chapter of the nixpkgs manual):
          #
          #   * agdaPackages.standard-library  (Data.*, Function.*, Relation.*)
          #   * agdaPackages.agda2hs-base      (Haskell.Prelude, ...)
          #
          # No GitHub fallbacks are needed, and nothing pins an Agda *version*:
          # the versions shipped by nixpkgs are whatever works together.
          agda = pkgs.agda.withPackages (p: [
            p.standard-library
            p.agda2hs-base
          ]);

          # Point AGDA_DIR at a store directory that (a) lists the two libraries
          # above in `libraries` and (b) makes them the defaults. Setting
          # AGDA_DIR makes Agda use this directory instead of ~/.agda, so the
          # host defaults (which also list cubical, scope, ...) cannot leak in.
          agdaDir = pkgs.runCommand "website-agda-dir" { } ''
            mkdir -p $out
            ln -s ${agda.passthru.libraryFile} $out/libraries
            printf 'standard-library\nagda2hs-base\n' > $out/defaults
          '';

          tools = with pkgs; [ just inotify-tools rsync python3 git cacert ];
        in
        {
          # Only the Agda environment is packaged by Nix. The site generator
          # itself needs pandoc >= 3.14, which is newer than any nixpkgs
          # snapshot, so it is built with cabal instead (locally, and in CI via
          # haskell-actions).
          packages = {
            inherit agda;
            default = agda;
          };

          devShells = {
            # Agda + command line tools. Uses the GHC and cabal already on your
            # PATH, so your existing cabal store keeps working.
            default = pkgs.mkShell {
              packages = tools ++ [ agda ];
              AGDA_DIR = agdaDir;
              shellHook = ''
                echo "Website dev shell — \`just\` builds, \`just watch\` previews."
                echo "Agda: $(agda --version)"
                if ! command -v cabal >/dev/null 2>&1; then
                  echo "warning: \`cabal\` is not on PATH; install GHC/cabal (e.g. ghcup)." >&2
                fi
              '';
            };

            # Everything, including a Nix-provided Haskell toolchain.
            full = pkgs.mkShell {
              packages = tools ++ [ agda pkgs.ghc pkgs.cabal-install ];
              AGDA_DIR = agdaDir;
              shellHook = ''
                echo "Website dev shell (Nix GHC $(ghc --numeric-version), cabal $(cabal --numeric-version))."
                echo "Run \`cabal build\` once to populate dist-newstyle for this GHC."
              '';
            };
          };
        };
    in
    {
      packages = nixpkgs.lib.genAttrs systems (s: (perSystem s).packages);
      devShells = nixpkgs.lib.genAttrs systems (s: (perSystem s).devShells);
    };
}
