import Gamelib.Core.Linear

namespace GamelibTest.Linear
open Gamelib.Linear

private def swap : Matrix := #[#[0,2,3,4],#[3,0,5,9]]
#guard solve swap == some #[#[5/3,3],#[3/2,2]]
#guard solve #[] == some #[]
#guard solve #[#[0,0]] == none
#guard solve #[#[1,1,0],#[1,1,1]] == none
#guard solve #[#[1,2],#[2,3]] == none
#guard solve #[#[1,2,3],#[2]] == none
#guard !satisfies swap #[#[5/3,3],#[3/2,1]]
#guard !satisfies swap #[#[5/3],#[3/2,2]]
#guard !satisfies swap #[]

end GamelibTest.Linear
