import Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! The two far branches are kept distinct throughout. -/
namespace Tail41
open Triple

theorem outside_hi (n : ℕ) : (outside n).hi = 2^n+1 := by
  simp [outside, plus, mul, free_hi, forced_hi]

theorem outside_mid (n : ℕ) : (outside n).mid = (free n).mid + 2^n + n := by
  simp [outside, plus, mul, forced_hi, forced_mid, free_hi]

theorem barred_hi (a p : ℕ) : (barred a p).hi = 2^p := by
  simp [barred, mul, plus, shift, forced_hi, free_hi]

theorem barred_mid (a p : ℕ) :
    (barred a p).mid = 2^p * (a+1+2^(a+1)) + (free p).mid := by
  simp [barred, mul, plus, shift, forced_hi, forced_mid, free_hi]

theorem branch_hi (n p : ℕ) : (branch n p).hi = 2^n + 1 + 2^p := by
  simp only [branch, plus, mul, forced_hi, one_mul, barred_hi, outside_hi]

theorem branch_mid (n p : ℕ) :
    (branch n p).mid = (free n).mid + 2^n + n + p*(2^n+1) + (barred n p).mid := by
  simp only [branch, plus, mul, forced_hi, forced_mid, one_mul, outside_mid, outside_hi]

theorem twice_mid (n p : ℕ) :
    2 * (branch n p).mid =
      4 * 2^n * 2^p + (2*p+2+n) * 2^n + (2*n+2*p) + (2*n+2+p) * 2^p := by
  rw [branch_mid, barred_mid, pow_succ]
  simp only [mul_add, free_mid]
  ring

theorem barred_lower (n p : ℕ) : 2 * 2^n * 2^p ≤ (barred n p).mid := by
  rw [barred_mid, pow_succ]
  calc
    _ = 2^p * (2^n*2) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)

theorem scale_lower {p : ℕ} (hp : 4 ≤ p) : 4*p ≤ 2^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem far_lower {n p : ℕ} (h : 2*p+3 ≤ n) : 8 * (2^p)^2 ≤ 2^n := by
  calc
    _ = 2^(2*p+3) := by rw [pow_add, mul_comm 2 p, pow_mul]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

/-- An elementary uniform upper bound on the first-order term. -/
theorem mid_estimate {p n y u : ℕ} (hp : 4 ≤ p) (hn : n ≤ 2*p+6)
    (hy : 4*p ≤ y) (hu : 8*y^2 ≤ u) :
    4*u*y + (2*p+2+n)*u + (2*n+2*p) + (2*n+2+p)*y ≤ 2*(3*u*y) := by
  have h₁ : 2*(2*p+2+n) ≤ 3*y := by omega
  have h₂ : 2*n+2*p ≤ 4*y := by omega
  have h₃ : 2*n+2+p ≤ 4*y := by omega
  have h₄ : 2 ≤ y := by omega
  have h₅ : 4*y ≤ 4*y^2 := by nlinarith
  linarith only [Nat.mul_le_mul_right u h₁, h₂, Nat.mul_le_mul_right y h₃,
    h₅, hu, Nat.mul_le_mul_left u h₄]

theorem hi_estimate {y u : ℕ} (hy : 16 ≤ y) (hu : 8*y^2 ≤ u) :
    32 * (u + 1 + y) ≤ 33 * u := by
  nlinarith

structure ArmBounds (n p : ℕ) : Prop where
  far : 8 * (2^p)^2 ≤ 2^n
  lower : 2^n ≤ (branch n p).hi
  upper : 32 * (branch n p).hi ≤ 33 * 2^n
  middle : (branch n p).mid ≤ 3 * 2^n * 2^p
  barred_le : (barred n p).mid ≤ 3 * 2^n * 2^p

theorem arm_bounds {n p : ℕ} (hp : 4 ≤ p) (hl : 2*p+3 ≤ n) (hr : n ≤ 2*p+6) :
    ArmBounds n p := by
  have hy := scale_lower hp
  have hu := far_lower hl
  have hm : (branch n p).mid ≤ 3 * 2^n * 2^p := by
    have h := mid_estimate hp hr hy hu
    rw [← twice_mid] at h
    omega
  exact ⟨hu, by rw [branch_hi]; omega, by rw [branch_hi]; exact hi_estimate (by omega) hu,
    hm, le_trans (by rw [branch_mid]; exact Nat.le_add_left _ _) hm⟩

end Tail41
