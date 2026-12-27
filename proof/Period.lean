import Triple
import Mathlib.Tactic.IntervalCases

/-! One full period at the smallest scale, checked by kernel reduction. -/
namespace Tail41
open Triple

def left (p j : ℕ) := 2*p + 3 + j/2
def right (p j : ℕ) := 2*p + 3 + (j+1)/2

def counts (p j : ℕ) : Triple := value (left p j) p (p+1) p (right p j)

def Breaks (v : Triple) : Prop := v.mid^2 < v.lo * v.hi

instance (v : Triple) : Decidable (Breaks v) := inferInstanceAs (Decidable (v.mid^2 < v.lo * v.hi))

theorem size_formula (p j : ℕ) :
    5+left p j+p+(p+1)+p+right p j = 12 + j + 7*p := by
  unfold left right
  omega

theorem split_order {m : ℕ} (h : 33 ≤ m) :
    ∃ p j : ℕ, 3 ≤ p ∧ j < 7 ∧ m = 12+j+7*p :=
  ⟨(m-12)/7, (m-12)%7, by omega, by omega, by omega⟩

theorem base0 : counts 3 0 = ⟨272465, 20730788, 1623529558⟩ := by decide +kernel
theorem base1 : counts 3 1 = ⟨539217, 40398069, 3240732154⟩ := by decide +kernel
theorem base2 : counts 3 2 = ⟨1068113, 78686790, 6466780655⟩ := by decide +kernel
theorem base3 : counts 3 3 = ⟨2125905, 155782807, 12954517813⟩ := by decide +kernel
theorem base4 : counts 3 4 = ⟨4232273, 308394728, 25947128012⟩ := by decide +kernel
theorem base5 : counts 3 5 = ⟨8445009, 615705401, 52079663540⟩ := by decide +kernel
theorem base6 : counts 3 6 = ⟨16852049, 1229237130, 104524234477⟩ := by decide +kernel

theorem front {j : ℕ} (hj : j < 7) : Breaks (counts 3 j) := by
  interval_cases j <;> simp only [base0, base1, base2, base3, base4, base5, base6] <;>
    decide +kernel

theorem first_tail : counts 4 0 = ⟨4272417, 585597315, 163030601619⟩ := by decide +kernel

end Tail41
