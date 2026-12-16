# Working on gamelib

## Package boundaries

Use `gamelib` for the project and Lake package. Use `Gamelib` for the Lean library, imports and namespace. Keep `Gamelib` as the sole default Lake target. Put reusable definitions and proofs in `Gamelib/` and regression tests in `GamelibTest/`. Keep builds and tests self-contained.

Add GitHub Actions workflows only at the user's request.

## Lean changes

- Use the version in `lean-toolchain`. Read the [module guide](docs/Modules.md) and the affected code.
- Prefer exact fractions for rates, probabilities and other rational values. Use short decimals when a display rule specifies a fixed precision.
- Use ordinary Lean declarations. Let callers choose project-specific types, identifiers, units and parameters.
- Extend an existing module when the definition fits its scope. Import dependencies directly, avoid cycles and expose public modules through `Gamelib.lean`.
- Preserve public names and behavior. Document any changes to imports, units, endpoints, ordering or failure conditions.
- Use `#guard` for concrete cases and theorems for quantified claims. Test boundaries and include a failing input when changing a rule. Complete proofs without placeholders or new axioms.

## Documentation

Write all documentation, code comments and docstrings in English. Update the relevant guide when you change an API or its guarantees.

Start the [README](README.md) with a brief description. Use three sections, `Installation`, `Example` and `Documentation`. Keep one runnable snippet under `Example`. Keep walkthroughs in `manual/Guide/` and the module index and build instructions in `docs/Modules.md`. Keep repository policies here and test coverage in the [test guide](GamelibTest/README.md).

Apply `stop-slop` when editing prose. Lead with the task or result. Replace vague claims with the input, observed behavior and limits of the check. Cut repeated introductions and rhetorical questions. Keep technical qualifications. Distinguish a single trace from a finite sample or a proof about all reachable states. See the [verification guide](manual/Guide/Verification.lean).

Use the repository URL in installation examples. Avoid assumptions about local checkout names. Run each Lean snippet in a separate file. Check relative links and test dependency instructions in a temporary consumer project.

Keep API contracts in Lean docstrings and module introductions in `/-! ... -/` comments. Use Verso for walkthroughs with checked Lean examples. Link sections with `{ref ...}` and update the [task index](manual/Guide/Tasks.lean) when adding a task. Link the task description to its example and mark each API declaration with `{name}` so Verso checks that it resolves. Include declarations with `{docstring ...}` when the manual needs their signatures. Keep documentation dependencies in the [documentation projects](docs/Modules.md#build-the-documentation). Update their toolchains and pinned dependencies when changing the root Lean version. Exclude generated HTML from commits.

Place an import list such as “Import `Gamelib.Time.Schedule`.” immediately above each Verso Lean block. Separate modules with a comma and a space. Use “Continue in the same file.” for a block that extends the preceding example. Keep `open` commands in the example.

## Local checks

Run `lake test` from the repository root. Keep each test file self-contained. After changing documentation examples, run `(cd manual && lake test && lake exe manual)` from the repository root.

Check `git status --short` before editing and `git diff --check` before committing. Preserve unrelated changes. Keep the Lake manifest and toolchain consistent with the package configuration. Exclude build artifacts and temporary projects from commits.
