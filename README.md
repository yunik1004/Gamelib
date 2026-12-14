# Gamelib

Use Gamelib to write and verify game rules in Lean 4. With your own state and input types, you can find gaps in a decision table or prove that players can reach a goal from every reachable state.

[Module guide](docs/Modules.md) · [Verification guide](docs/Verification.md) · [Contributor instructions](AGENTS.md)

## Add Gamelib to a project

Use [Lean 4.36.0](lean-toolchain). Gamelib has [no external package dependencies](lakefile.toml).

Add Gamelib to your project's `lakefile.toml`. This example tracks `main`. To pin a release or commit, set `rev` to a tag or commit hash.

```toml
[[require]]
name = "gamelib"
git = "https://github.com/yunik1004/Gamelib.git"
rev = "main"
```

From your project root, update the package `gamelib` and build the library `Gamelib`.

```sh
lake update gamelib
lake build Gamelib
```

## Check a time boundary

A `Window` includes its start and excludes its end. At time 10, only the second window is active.

Save this example as `Check.lean` and run `lake env lean Check.lean`.

```lean
import Gamelib
open Gamelib

def first : Window := ⟨0, 10, by decide⟩
def second : Window := ⟨10, 20, by decide⟩

#guard !first.active 10
#guard second.active 10
#guard !first.overlap second
```

For scheduling alone, replace the first line with `import Gamelib.Time.Schedule`. To accept input at both endpoints, use [Interval](Gamelib/Time/Spacetime.lean).

## Develop Gamelib

Run `lake build` to build [Gamelib](Gamelib.lean) alone. To build the library and run the [regression tests](GamelibTest/), run this command from the repository root.

```sh
lake test
```

Both commands treat Lean warnings as errors. See the [verification guide](docs/Verification.md) for individual tests and how to interpret their results.

You can build and test Gamelib with this checkout alone. We keep game specifications and authoring tools in `gamelib-examples`. We use `gamelib-benchmarks` to compare specifications against source material and evaluate expressiveness.
