# Working on Gamelib

## Package boundaries

Keep `Gamelib` as the sole default Lake target. Build and test from this checkout alone.

| Repository | Contents |
|---|---|
| `gamelib` | Reusable definitions and proofs in `Gamelib/`, regression tests in `GamelibTest/` |
| `gamelib-examples` | Game specifications, assets, file readers and report generators |
| `gamelib-benchmarks` | Corpus data and evaluation fixtures |

Both downstream projects import Gamelib. Keep their imports, paths and dependencies out of this package. Add GitHub Actions workflows only at the user's request.

## Lean changes

- Use the version in `lean-toolchain`. Read the [module guide](docs/Modules.md) and the affected code.
- Use ordinary Lean declarations. Let callers choose project-specific types, identifiers, units and parameters.
- Extend an existing module when the definition fits its scope. Import dependencies directly, avoid cycles and expose public modules through `Gamelib.lean`.
- Preserve public names and behavior. Document any changes to imports, units, endpoints, ordering or failure conditions.
- Use `#guard` for concrete cases and theorems for quantified claims. Test boundaries and include a failing input when changing a rule. Complete proofs without placeholders or new axioms.

## Documentation

Write all documentation, code comments and docstrings in English. Update the relevant guide when you change an API or its guarantees.

Start the [README](README.md) with a brief description. Use three sections, `Installation`, `Example` and `Documentation`. Keep one runnable snippet under `Example`. Put walkthroughs and API details in `docs/`. Keep repository policies here and test coverage in the [test guide](GamelibTest/README.md).

Apply `stop-slop` when editing prose. Lead with the task or result. Replace vague claims with the input, observed behavior and limits of the check. Cut repeated introductions and rhetorical questions. Keep technical qualifications. Distinguish a single trace from a finite sample or a proof about all reachable states. See the [verification guide](docs/Verification.md).

Use the repository URL in installation examples. Avoid assumptions about local checkout names. Run each Lean snippet in a separate file. Check relative links and test dependency instructions in a temporary consumer project.

## Local checks

Run `lake test` from the repository root. Keep each test file self-contained.

Check `git status --short` before editing and `git diff --check` before committing. Preserve unrelated changes. Keep the Lake manifest and toolchain consistent with the package configuration. Exclude build artifacts and temporary projects from commits.
