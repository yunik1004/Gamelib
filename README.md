# gamelib

gamelib is a Lean 4 library for modeling game rules, checking input traces and proving properties of game states.

## Installation

Use [Lean 4.36.0](lean-toolchain). Add the following dependency to your project's `lakefile.toml`.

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

A window includes its first tick and excludes its end tick. Save this example as `Check.lean` and run `lake env lean Check.lean`.

```lean
import Gamelib
open Gamelib

def inputWindow : Window := ⟨0, 10, by decide⟩

#guard inputWindow.active 0
#guard !inputWindow.active 10
```

## Documentation

- [Find a checked example by task](manual/Guide/Tasks.lean)
- [Look up a module and its imports](docs/Modules.md#module-index)
- [Build the manual and API reference](docs/Modules.md#build-the-documentation)
