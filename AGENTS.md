# Working on gamelib

## Before editing

- Run `git status --short` and preserve unrelated changes.
- Use the Lean version in [lean-toolchain](lean-toolchain). Read the relevant [module guide](docs/Modules.md) sections and the code you plan to change.
- Use parallel agents for independent tasks throughout development. Agree on shared signatures and assign each file to one writer. Give each available agent the next independent task while other work and checks continue.

## Package boundaries

- Use `gamelib` for the project and Lake package. Use `Gamelib` for the Lean library, imports and namespace. Keep `Gamelib` as the sole default Lake target.
- Put reusable definitions and proofs in `Gamelib/` and regression tests in `GamelibTest/`. Keep builds and tests self-contained. Each test file must run independently.
- Keep mathlib-dependent proofs and tests in the [optional proof project](docs/Modules.md#verify-real-bounds). Keep documentation dependencies in the [documentation projects](docs/Modules.md#build-the-documentation).
- When changing Lean versions, update all project toolchains, the README version, the mathlib release tag and the pinned documentation dependencies. Keep Lake manifests consistent with their package configurations.
- Add GitHub Actions workflows only at the user's request.

## Lean changes

- Use ordinary Lean declarations. Let callers choose project-specific types, identifiers, units and parameters.
- Prefer exact fractions for rational values. Use short decimals when a display rule specifies fixed precision.
- Extend an existing module when the definition fits its scope. Import dependencies directly, avoid cycles and expose public modules through [Gamelib.lean](Gamelib.lean).
- Preserve public names and behavior. Document changes to imports, units, endpoints, ordering or failure conditions.
- Use `#guard` for concrete cases and theorems for quantified claims. Test boundaries and include a failing input when changing a rule. Complete proofs without placeholders or new axioms.

## Documentation

Write documentation, code comments and docstrings in English. Apply `stop-slop` to prose. Lead with the task or result. State the inputs, observed behavior and limits of each check. Distinguish a single trace, a finite sample and a proof about all reachable states. See the [verification guide](manual/Guide/Verification.lean).

Update the relevant guide whenever an API or its guarantees change.

| Location | Content |
|---|---|
| [README.md](README.md) | Brief description followed by `Installation`, `Example` and `Documentation`. Include one runnable Lean snippet under `Example`. |
| [docs/Modules.md](docs/Modules.md) | Module index, import guidance, API limits and build instructions |
| `manual/Guide/` | Verso walkthroughs with checked Lean examples |
| Lean source | API contracts in docstrings and module introductions in `/-! ... -/` comments |
| [GamelibTest/README.md](GamelibTest/README.md) | Test index and coverage |
| AGENTS.md | Repository policies and contributor checks |

Use the repository URL in installation examples. Avoid assumptions about local checkout names.

### Verso examples

- Link sections with `{ref ...}`. Add each new task to the [task index](manual/Guide/Tasks.lean) and link its description to the example.
- Mark API names with `{name}` so Verso checks that they resolve. Use `{docstring ...}` when readers need the signature.
- Place an import list such as “Import `Gamelib.Time.Schedule`.” immediately above each Lean block. Separate modules with a comma and a space. For a continuation, write “Continue in the same file.” Keep `open` commands in the example.

## Checks

Run the full checks on the combined changes from the repository root.

| When | Check |
|---|---|
| Every change | `lake test` |
| Documentation changes | Check relative links and run each standalone Lean snippet in a separate file. After changing examples, run `(cd manual && lake test && lake exe manual)`. |
| Installation instructions | Test the dependency in a temporary consumer project. |
| Optional proofs or the calculations they verify | `(cd proofs && lake build && lake test)` |
| Before committing | Run `git diff --check`. Exclude generated HTML, build artifacts and temporary projects. |
