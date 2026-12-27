import Counting

/-! Pairing a pair of exposed roots charges the empty state exactly one slot.
The two rooted counts and the central matching-pair formula meet here. -/
open Polynomial
noncomputable section
namespace Tail41

/-- Counts when the root has not yet been matched. -/
structure Exposed (T : Tree) (n : ℕ) (f g : ℕ[X]) : Prop where
  off : Mirror n T.without f
  on : Mirror (n+1) T.withRoot g

/-- Counts when all vertices are matched. -/
structure Closed (T : Tree) (n : ℕ) (f g : ℕ[X]) : Prop where
  off : Mirror n T.without f
  on : Mirror n T.withRoot g

open Tail41.Tree
variable {S T : Tree} {m n : ℕ} {f g h k : ℕ[X]}

theorem Closed.total (u : Closed T n f g) : Mirror n T.total (f+g) :=
  T.total_eq.symm ▸ (u.off.add u.on)

theorem Exposed.total (u : Exposed T n f g) : Mirror (n+1) T.total (X*f+g) :=
  T.total_eq.symm ▸ (u.off.raise.add u.on)

/-- Adding a perfectly matched subtree leaves the old root exposed. -/
theorem Exposed.attach (u : Exposed S m f g) (v : Closed T n h k) :
    Exposed (S.graft T) (m+n) (f*(h+k)) (g*h) := by
  constructor
  · rw [without_graft]
    exact u.off.mul v.total
  · rw [withRoot_graft, show m+n+1 = m+1+n by omega]
    exact u.on.mul v.off

/-- Joining two exposed roots pairs them. Their joint absence consumes one place. -/
theorem Exposed.close (u : Exposed S m f g) (v : Exposed T n h k) :
    Closed (S.graft T) (m+n+1) (f*(X*h+k)) (g*h) := by
  constructor
  · rw [without_graft, Nat.add_assoc]
    exact u.off.mul v.total
  · rw [withRoot_graft, show m+n+1 = m+1+n by omega]
    exact u.on.mul v.off

theorem dot_profile : Exposed dot 0 1 1 :=
  ⟨without_dot.symm ▸ Mirror.one, withRoot_dot.symm ▸ Mirror.selected⟩

def P : ℕ[X] := 2 + X
def Q : ℕ[X] := 1 + X

theorem edge_profile : Closed (dot.graft dot) 1 Q 1 := by
  simpa only [Q, one_mul, mul_one, add_comm X 1] using dot_profile.close dot_profile

theorem star_profile : ∀ n : ℕ, Exposed (Tree.star n) n (P^n) (Q^n)
  | 0 => by simpa only [Tree.star, pow_zero] using dot_profile
  | n+1 => by
    simpa only [Tree.star, pow_succ, show Q+1=P by unfold P Q; ring] using
      (star_profile n).attach edge_profile

/-- Outer-pair polynomials, all choices and choices excluding the unattached end. -/
def W (a : ℕ) := Q * P^a + Q^a
def Woff (a : ℕ) := X * P^a + Q^a

/-- Arm polynomials, excluding the root and allowing it. -/
def Z (a b : ℕ) := P^b * (Q^(a+1) + X * P^(a+1))
def H (a b : ℕ) := Q^b * W a + Z a b

theorem outer_profile (a : ℕ) : Closed (outer a) (a+1) (Woff a) (P^a) := by
  simpa only [outer, Woff, zero_add, one_mul] using dot_profile.close (star_profile a)

theorem middle_profile (a : ℕ) :
    Exposed (dot.graft (outer a)) (a+1) (W a) (Woff a) := by
  have h : Woff a + P^a = W a := by unfold Woff W Q; ring
  simpa only [zero_add, one_mul, h] using dot_profile.attach (outer_profile a)

theorem arm_profile (a b : ℕ) :
    Closed (arm a b) (a+b+2) (Z a b) (Q^b * W a) := by
  have h : X * W a + Woff a = Q^(a+1) + X * P^(a+1) := by
    rw [pow_succ, pow_succ]
    unfold W Woff P Q
    ring
  simpa only [arm, Z, h, show b + (a+1) + 1 = a+b+2 by omega] using
    (star_profile b).close (middle_profile a)

theorem sides_profile (a b d e : ℕ) :
    Exposed (sides a b d e) (a+b+d+e+4) (H a b * H e d) (Z a b * Z e d) := by
  have hh (i j : ℕ) : Z i j + Q^j * W i = H i j := add_comm _ _
  simpa only [sides, one_mul, hh, show 0+(a+b+2)+(e+d+2) = a+b+d+e+4 by omega] using
    (dot_profile.attach (arm_profile a b)).attach (arm_profile e d)

/-- U_C chosen, V_C chosen, and both absent, in that order. -/
def central (a b c d e : ℕ) : ℕ[X] :=
  Q^c * H a b * H e d + P^c * Z a b * Z e d + X * P^c * H a b * H e d

theorem central_mirror (a b c d e : ℕ) :
    Mirror (5+a+b+c+d+e) (family a b c d e).total (central a b c d e) := by
  have h := ((star_profile c).close (sides_profile a b d e)).total
  rw [show c+(a+b+d+e+4)+1 = 5+a+b+c+d+e by omega] at h
  have hF : P^c * (X * (H a b * H e d) + Z a b * Z e d) +
      Q^c * (H a b * H e d) = central a b c d e := by unfold central; ring
  exact hF ▸ h

/-- All deficits up to the matching size read the ordinary independent-set counts. -/
theorem central_coeff (a b c d e r : ℕ) (hr : r ≤ 5+a+b+c+d+e) :
    (central a b c d e).coeff r =
      Tail41.a (family a b c d e).G (5+a+b+c+d+e-r) :=
  ((central_mirror a b c d e).read hr).trans (sizePoly_coeff _ _)

end Tail41
