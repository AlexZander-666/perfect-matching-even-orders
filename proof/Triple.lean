import Profiles
import Mathlib.Tactic.NormNum

/-! The exact degree-zero, one and two truncation of the central formula. -/
open Polynomial Finset
namespace Tail41

structure Triple where
  hi : ℕ
  mid : ℕ
  lo : ℕ
  deriving DecidableEq, Repr

namespace Triple

def plus (x y : Triple) : Triple := ⟨x.hi+y.hi, x.mid+y.mid, x.lo+y.lo⟩

def mul (x y : Triple) : Triple :=
  ⟨x.hi*y.hi, x.hi*y.mid+x.mid*y.hi, x.hi*y.lo+x.mid*y.mid+x.lo*y.hi⟩

def shift (x : Triple) : Triple := ⟨0,x.hi,x.mid⟩

/-- The first three coefficients of (k+X)^n, using integer arithmetic. -/
def block (k : ℕ) : ℕ → Triple
  | 0 => ⟨1,0,0⟩
  | n+1 => (block k n).mul ⟨k,1,0⟩

noncomputable def tip (f : ℕ[X]) : Triple := ⟨f.coeff 0, f.coeff 1, f.coeff 2⟩

theorem tip_add (f g : ℕ[X]) : tip (f+g) = (tip f).plus (tip g) := by
  simp [tip, plus]

theorem tip_mul (f g : ℕ[X]) : tip (f*g) = (tip f).mul (tip g) := by
  simp [tip, mul, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, add_assoc]

theorem tip_shift (f : ℕ[X]) : tip (X*f) = (tip f).shift := by
  rw [tip_mul]
  simp [tip, mul, shift, coeff_X]

theorem tip_block (k n : ℕ) :
    tip ((C k + X : ℕ[X]) ^ n) = block k n := by
  induction n with
  | zero => simp [tip, block, coeff_one]
  | succ n ih =>
    rw [pow_succ, tip_mul, ih, block]
    simp [tip, mul, coeff_X]

def free := block 2
def forced := block 1

theorem tip_P (n : ℕ) : tip (P^n) = free n := by
  simpa [P, free] using tip_block 2 n

theorem tip_Q (n : ℕ) : tip (Q^n) = forced n := by
  simpa [Q, forced] using tip_block 1 n

theorem tip_Q_one : tip Q = forced 1 := by simpa using tip_Q 1

def outside (a : ℕ) : Triple :=
  ((forced 1).mul (free a)).plus (forced a)

def barred (a b : ℕ) : Triple :=
  (free b).mul ((forced (a+1)).plus (free (a+1)).shift)

def branch (a b : ℕ) : Triple :=
  ((forced b).mul (outside a)).plus (barred a b)

def joint (c : ℕ) (h r z w : Triple) : Triple :=
  ((((forced c).mul h).mul r).plus (((free c).mul z).mul w)).plus
    ((((free c).mul h).mul r).shift)

def value (a b c d e : ℕ) : Triple :=
  joint c (branch a b) (branch e d) (barred a b) (barred e d)

theorem tip_outside (a : ℕ) : tip (W a) = outside a := by
  rw [W, tip_add, tip_mul, tip_Q_one, tip_P, tip_Q, outside]

theorem tip_barred (a b : ℕ) : tip (Z a b) = barred a b := by
  rw [Z, tip_mul, tip_add, tip_shift, tip_P, tip_P, tip_Q, barred]

theorem tip_branch (a b : ℕ) : tip (H a b) = branch a b := by
  rw [H, tip_add, tip_mul, tip_Q, tip_outside, tip_barred, branch]

theorem tip_value (a b c d e : ℕ) : tip (central a b c d e) = value a b c d e := by
  rw [central, mul_assoc X (P^c) (H a b), mul_assoc X _ (H e d), tip_add, tip_shift]
  simp only [tip_add, tip_mul, tip_Q, tip_P, tip_branch, tip_barred, value, joint]

theorem block_hi (k n : ℕ) : (block k n).hi = k^n := by
  induction n with
  | zero => simp [block]
  | succ n ih => simp only [block, mul, ih, pow_succ]

theorem block_mid (k n : ℕ) : k * (block k n).mid = n*k^n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    simp only [block, mul, block_hi, pow_succ]
    rw [mul_add, ← mul_assoc k (block k n).mid, ih]
    ring

theorem free_hi (n : ℕ) : (free n).hi = 2^n := block_hi 2 n
theorem free_mid (n : ℕ) : 2 * (free n).mid = n * 2^n := block_mid 2 n
theorem forced_hi (n : ℕ) : (forced n).hi = 1 := by simp [forced, block_hi]
theorem forced_mid (n : ℕ) : (forced n).mid = n := by simpa [forced] using block_mid 1 n

end Triple

open Triple Tail41.Tree

theorem tree_coefficients (a b c d e : ℕ) :
    value a b c d e =
      ⟨Tail41.a (family a b c d e).G (5+a+b+c+d+e),
       Tail41.a (family a b c d e).G (5+a+b+c+d+e-1),
       Tail41.a (family a b c d e).G (5+a+b+c+d+e-2)⟩ := by
  rw [← tip_value, tip, central_coeff _ _ _ _ _ 0 (by omega), Nat.sub_zero,
    central_coeff _ _ _ _ _ 1 (by omega), central_coeff _ _ _ _ _ 2 (by omega)]

end Tail41
