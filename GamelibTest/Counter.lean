import Gamelib.Presentation.Counter

open Gamelib
namespace CounterTest

def wallet : CounterFormat := { fullDigits := 12 }
#guard wallet.render 0 == "0"
#guard wallet.render 1000 == "1,000"
#guard wallet.render 999999999999 == "999,999,999,999"
#guard wallet.render (10^12) == "1.000e+12"
#guard wallet.render 1234499999999 == "1.234e+12"
#guard wallet.render 1234500000000 == "1.235e+12"
#guard wallet.render 9999500000000 == "1.000e+13"
#guard wallet.represented 9999500000000 == 10^13
#guard wallet.detail 9999500000000 == "9,999,500,000,000"
#guard wallet.budget (10^12) == 15
#guard wallet.budget 10 == 2
#guard wallet.render (10^500+1) == "1.000e+500"

def alt : CounterFormat :=
  { fullDigits := 7, decimalMark := ",", groupMark := " ", exponentMark := "×10^" }
#guard alt.render 9999999 == "9 999 999"
#guard alt.render 10000000 == "1,000×10^7"
#guard alt.render 9999500000 == "1,000×10^10"
#guard alt.budget 9999500000 == 11

def short : CounterFormat := { fullDigits := 0, places := 0, groupMark := "" }
#guard short.render 0 == "0"
#guard short.render 5 == "5e+0"
#guard short.render 95 == "1e+2"
#guard short.detail 1234567 == "1234567"
#guard ({ wallet with fullDigits := 1 } : CounterFormat).render 123 == "123"

#guard CounterFormat.nearest? 0 0 == none
#guard CounterFormat.nearest? 19 0 == none
#guard CounterFormat.nearest? 0 1 == some 0
#guard CounterFormat.nearest? 20 6 == some 3
#guard CounterFormat.nearest? 21 6 == some 4
#guard CounterFormat.nearest? 22 6 == some 4
#guard CounterFormat.nearest? 17 7 == some 2
#guard CounterFormat.nearest? 18 7 == some 3
#guard (List.range 64).all fun i =>
  let unit := i + 1
  (List.range 256).all fun n =>
    CounterFormat.nearest? n unit == some ((2*n+unit)/(2*unit))

private def precise : CounterFormat := { fullDigits := 1, places := 3 }
#guard (short.scientific? 0).isNone
#guard (precise.scientific? 99).isNone
#guard (precise.scientific? 999).isNone
#guard precise.scientific? 1000 == some ⟨1000,3⟩
#guard (wallet.scientific? 999999999999).isNone
#guard wallet.scientific? (10^12) == some ⟨1000,12⟩
#guard wallet.scientific? 9999499999999 == some ⟨9999,12⟩
#guard wallet.scientific? 9999500000000 == some ⟨1000,13⟩
#guard short.scientific? 95 == some ⟨1,2⟩

-- Compare represented values against an independent half-up integer formula.
#guard (List.range 4).all fun places =>
  let f : CounterFormat := { fullDigits := 2, places, groupMark := "__" }
  (List.range 2000).all fun n =>
    let unit := 10 ^ (n.repr.length - (places+1))
    let expected := if n < 100 then n else ((2*n+unit)/(2*unit))*unit
    f.represented n == expected && (f.render n).length ≤ f.budget 1999 &&
      ((f.detail n).replace "__" "").toNat? == some n

end CounterTest
