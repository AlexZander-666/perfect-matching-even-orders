import Arm

/-! Guaranteed positive contributions to the leading and third coefficients,
    and an upper bound on the entire middle coefficient. -/
namespace Tail41
open Triple

theorem center_hi (a p e : ℕ) :
    (value a p (p+1) p e).hi =
      (branch a p).hi * (branch e p).hi + 2 * (2^p)^3 := by
  simp only [value, joint, plus, mul, shift, forced_hi, free_hi, barred_hi, pow_succ 2 p]
  ring

theorem center_mid (a p e : ℕ) :
    (value a p (p+1) p e).mid =
      ((p+1+2*2^p)*(branch a p).hi*(branch e p).hi +
        (branch a p).mid*(branch e p).hi + (branch a p).hi*(branch e p).mid) +
      ((p+1)*(2^p)^3 + 2*(2^p)^2*((barred a p).mid+(barred e p).mid)) := by
  have hc : (free (p+1)).mid = (p+1)*2^p := by
    have h := free_mid (p+1)
    rw [pow_succ, ← mul_assoc] at h
    omega
  simp only [value, joint, plus, mul, shift, forced_hi, forced_mid, free_hi, barred_hi,
    pow_succ 2 p, hc]
  ring

theorem joint_lo (c : ℕ) (h r z w : Triple) :
    (free c).hi * z.mid * w.mid ≤ (joint c h r z w).lo := by
  simp only [joint, plus, mul, shift]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))

theorem center_lo (a p e : ℕ) :
    8 * 2^a * 2^e * (2^p)^3 ≤ (value a p (p+1) p e).lo := by
  refine le_trans ?_ (joint_lo _ _ _ _ _)
  rw [free_hi, pow_succ]
  calc
    _ = 2^p*2 * (2 * 2^a * 2^p) * (2 * 2^e * 2^p) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (barred_lower a p)) (barred_lower e p)

/-- U_C and the empty central pair together. Clear all denominators first. -/
theorem main_mid {c y u v l r s t : ℕ} (hc : 2*c ≤ y)
    (hl : 32*l ≤ 33*u) (hr : 32*r ≤ 33*v)
    (hs : s ≤ 3*u*y) (ht : t ≤ 3*v*y) :
    (c+2*y)*l*r + s*r + l*t ≤ 9*u*v*y := by
  have hy : 2*(c+2*y) ≤ 5*y := by omega
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul hy hl) hr
  have h₂ := Nat.mul_le_mul hs hr
  have h₃ := Nat.mul_le_mul hl ht
  linarith only [h₁, h₂, h₃, Nat.zero_le (u*v*y)]

/-- The contribution with V_C selected. -/
theorem side_mid {c y u v z w : ℕ} (hc : 2*c ≤ y) (hy : 16 ≤ y)
    (hu : 8*y^2 ≤ u) (hv : 8*y^2 ≤ v)
    (hz : z ≤ 3*u*y) (hw : w ≤ 3*v*y) :
    c*y^3 + 2*y^2*(z+w) ≤ 2*u*v*y := by
  have cy : 2*c ≤ v := hc.trans (by nlinarith)
  have yu : y^2 ≤ u := by omega
  have h₁ := Nat.mul_le_mul_right y (Nat.mul_le_mul cy yu)
  have h₂ := Nat.mul_le_mul_right (v*y) hu
  have h₃ := Nat.mul_le_mul_right (u*y) hv
  have h₄ := Nat.mul_le_mul_left (2*y^2) (Nat.add_le_add hz hw)
  linarith only [h₁, h₂, h₃, h₄]

theorem middle_bound {a p e : ℕ} (hp : 4 ≤ p) (l : ArmBounds a p) (r : ArmBounds e p) :
    (value a p (p+1) p e).mid ≤ 11 * 2^a * 2^e * 2^p := by
  have hy := scale_lower hp
  have hc : 2*(p+1) ≤ 2^p := by omega
  rw [center_mid]
  exact (Nat.add_le_add (main_mid hc l.upper r.upper l.middle r.middle)
    (side_mid hc (by omega) l.far r.far l.barred_le r.barred_le)).trans (le_of_eq (by ring))

/-- Uniform slack at and beyond the first scale for which the estimate works. -/
theorem margin {a p e : ℕ} (hp : 4 ≤ p) (l : ArmBounds a p) (r : ArmBounds e p) :
    (value a p (p+1) p e).mid^2 + (8*2^p-121)*(2^a*2^e*2^p)^2 ≤
    (value a p (p+1) p e).lo * (value a p (p+1) p e).hi := by
  have hy := scale_lower hp
  have he : 121 + (8*2^p-121) = 8 * 2^p := by omega
  have h₀ : 2^a*2^e ≤ (value a p (p+1) p e).hi := by
    rw [center_hi]
    exact (Nat.mul_le_mul l.lower r.lower).trans (Nat.le_add_right _ _)
  calc
    _ ≤ (11 * 2^a * 2^e * 2^p)^2 + (8*2^p-121)*(2^a*2^e*2^p)^2 :=
      Nat.add_le_add_right (Nat.pow_le_pow_left (middle_bound hp l r) _) _
    _ = (121 + (8*2^p-121))*(2^a*2^e*2^p)^2 := by ring
    _ = (8 * 2^a * 2^e * (2^p)^3) * (2^a*2^e) := by rw [he]; ring
    _ ≤ _ := Nat.mul_le_mul (center_lo a p e) h₀

theorem uniform_break {a p e : ℕ} (hp : 4 ≤ p)
    (ha : 2*p+3 ≤ a) (ha' : a ≤ 2*p+6) (he : 2*p+3 ≤ e) (he' : e ≤ 2*p+6) :
    Breaks (value a p (p+1) p e) := by
  have hy := scale_lower hp
  have h : 0 < 8 * 2^p - 121 := by omega
  have hm : 0 < (8*2^p-121)*(2^a*2^e*2^p)^2 := Nat.mul_pos h (by positivity)
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right hm)
    (margin hp (arm_bounds hp ha ha') (arm_bounds hp he he'))

theorem tail {p j : ℕ} (hp : 4 ≤ p) (hj : j < 7) : Breaks (counts p j) := by
  unfold counts left right
  apply uniform_break hp <;> omega

theorem all_scales {p j : ℕ} (hp : 3 ≤ p) (hj : j < 7) : Breaks (counts p j) := by
  rcases hp.eq_or_lt with rfl | h
  · exact front hj
  · exact tail h hj

end Tail41
