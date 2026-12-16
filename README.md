# gamelib

gamelib is a Lean 4 library for modeling game rules, checking input traces and proving properties of game states.

## Installation

Use [Lean 4.36.0](lean-toolchain). Add this dependency to your project's `lakefile.toml`.

```toml
[[require]]
name = "gamelib"
git = "https://github.com/yunik1004/gamelib.git"
rev = "main"
```

Run these commands from your project root.

```sh
lake update gamelib
lake build Gamelib
```

## Example

Save this code as `Check.lean` and run `lake env lean Check.lean`.

```lean
import Gamelib
open Gamelib

def inputWindow : Window := ⟨0, 10, by decide⟩

#guard inputWindow.active 0
#guard !inputWindow.active 10
```

## Documentation

- [Build the API reference and manual](docs/Modules.md#build-the-documentation) with doc-gen4 and Verso.
- [Find an API by task](manual/Guide/Tasks.lean) links design questions to examples.
- [Show a dash recharge on the HUD](manual/Guide/Dash.lean) connects a clock forecast to a visual cue.
- [Module guide](docs/Modules.md) covers available APIs and their boundary conditions.
- [Verification guide](manual/Guide/Verification.lean) shows how to audit rules, diagnose failed transitions and prove reachability.
