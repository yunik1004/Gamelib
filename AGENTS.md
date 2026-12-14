# Working on Gamelib

## Repository scope

This repository contains the reusable Lean package `gamelib`. Its public entry point is `Gamelib.lean`. Keep `Gamelib` as the sole default Lake target. Library builds and tests must work from this repository alone.

- Keep reusable definitions and proofs under `Gamelib/` and package regression tests under `GamelibTest/`.
- Game specifications, production assets, file readers and report generators belong in the separate `gamelib-examples` repository. Corpus data and evaluation fixtures belong in `gamelib-benchmarks`.
- Both consumers depend on Gamelib. Keep their imports, paths and dependencies out of the package. A sibling checkout is optional for testing a downstream migration.
- Keep the package free of GitHub Actions workflows unless the user explicitly requests one.

## Lean changes

1. Read the affected modules and [module guide](docs/Modules.md). Use the toolchain in `lean-toolchain`.
2. Use ordinary Lean declarations. Let callers supply project-specific types, identifiers, units and parameters. Prefer a small extension to an existing abstraction when it fits.
3. Place a module under the corresponding domain directory. Import only its dependencies inside the library. Keep the import graph acyclic and expose intended public functionality through `Gamelib.lean`.
4. Preserve existing public names and semantics when possible. Document changes to import paths, units, interval endpoints, ordering or failure behavior.
5. Write code comments and docstrings in English. Keep the README and user guides in Korean. Update the relevant guide when a public API or its guarantees change.

## Verification

Run the following commands from the repository root. A successful default build does not run the test files.

```sh
lake build
for file in GamelibTest/*.lean; do
  lake env lean "$file" || exit 1
done
```

- Add boundary cases and a failing input for changed rules where applicable. Use `#guard` for concrete computations and theorems for quantified guarantees.
- Name the assumptions behind a proof. State whether a result covers a trace, an enumerated domain or all reachable states. See [verification](docs/Verification.md).
- Do not leave proof placeholders or introduce axioms to bypass proofs.
- For documentation changes, run each Lean snippet as a separate file and check relative links. For dependency instructions, verify them in a temporary consumer project.

## Git hygiene

Review `git status --short` before editing and `git diff --check` before committing. Preserve unrelated changes. Keep the tracked Lake manifest and toolchain file consistent with the package configuration. Leave build artifacts and temporary consumers outside version control.
