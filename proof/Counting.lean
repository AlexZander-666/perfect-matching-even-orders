import Matching
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Ring

/-! Ordinary independent-set polynomials and their rooted recurrence. -/
open SimpleGraph Finset Polynomial
noncomputable section
namespace Tail41

/-- The polynomial of a family of vertex subsets, counted by their actual sizes. -/
def sizePoly {V : Type} (F : Finset (Finset V)) : ℕ[X] := ∑ s ∈ F, X ^ s.card

theorem sizePoly_coeff {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    (sizePoly (independent G)).coeff n = a G n := by
  simp only [sizePoly, a, finsetSum_coeff, coeff_X_pow, Finset.card_filter, eq_comm]

namespace Tree

theorem sizePoly_box {U V : Type} (F : Finset (Finset U)) (E : Finset (Finset V)) :
    sizePoly (box F E) = sizePoly F * sizePoly E := by
  rw [sizePoly, box, sum_map, sum_product, sizePoly, sizePoly, sum_mul]
  simp [Finset.mul_sum, pow_add]

variable (T L R : Tree)

def without : ℕ[X] := sizePoly T.off
def withRoot : ℕ[X] := sizePoly T.on
def total : ℕ[X] := sizePoly (independent T.G)

theorem total_eq : T.total = T.without + T.withRoot := by
  classical
  unfold total without withRoot sizePoly
  rw [decompose, Finset.sum_union T.off_disjoint_on]

/-- Ordinary root recurrence when an extra child subtree is attached. -/
theorem without_graft : (L.graft R).without = L.without * R.total :=
  (congrArg sizePoly (off_graft L R)).trans (sizePoly_box _ _)

theorem withRoot_graft : (L.graft R).withRoot = L.withRoot * R.without :=
  (congrArg sizePoly (on_graft L R)).trans (sizePoly_box _ _)

theorem indep_dot (s : Finset dot.V) : dot.G.IsIndepSet s :=
  (indep_iff _ _).mpr fun _ _ _ _ h ↦ h.elim

theorem off_dot : dot.off = {∅} := by
  ext s
  rw [mem_off, mem_singleton]
  exact ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun _ ↦ h.2,
    fun h ↦ ⟨indep_dot s, h.symm ▸ notMem_empty _⟩⟩

theorem on_dot : dot.on = {{dot.r}} := by
  ext s
  rw [mem_on, mem_singleton]
  exact ⟨fun h ↦ Finset.ext fun _ ↦ ⟨fun _ ↦ mem_singleton_self _, fun _ ↦ h.2⟩,
    fun h ↦ ⟨indep_dot s, h.symm ▸ mem_singleton_self _⟩⟩

theorem without_dot : dot.without = 1 := by simp [without, off_dot, sizePoly]

theorem withRoot_dot : dot.withRoot = X := by simp [withRoot, on_dot, sizePoly]

end Tree

/-- Reversing at a certified upper bound keeps track of missed places, even for
    a root state whose largest independent set falls short of that bound. -/
structure Mirror (n : ℕ) (f g : ℕ[X]) : Prop where
  bound : f.natDegree ≤ n
  reversed : reflect n f = g

namespace Mirror
variable {m n : ℕ} {f g h k : ℕ[X]}

theorem add (u : Mirror n f g) (v : Mirror n h k) : Mirror n (f+h) (g+k) :=
  ⟨natDegree_add_le_of_degree_le u.bound v.bound,
    (reflect_add _ _ _).trans (congrArg₂ (· + ·) u.reversed v.reversed)⟩

theorem mul (u : Mirror m f g) (v : Mirror n h k) : Mirror (m+n) (f*h) (g*k) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add u.bound v.bound),
    (reflect_mul _ _ u.bound v.bound).trans (congrArg₂ (· * ·) u.reversed v.reversed)⟩

theorem one : Mirror 0 1 1 :=
  ⟨by simp, by simp⟩

theorem freeSlot : Mirror 1 1 X :=
  ⟨by simp, by simp⟩

theorem selected : Mirror 1 X 1 :=
  ⟨by simp, by simp⟩

theorem raise (u : Mirror n f g) : Mirror (n+1) f (X*g) := by
  simpa [mul_comm g X] using u.mul freeSlot

theorem read (u : Mirror n f g) {r : ℕ} (hr : r ≤ n) :
    g.coeff r = f.coeff (n-r) := by
  rw [← u.reversed, coeff_reflect, revAt_le hr]

end Mirror
end Tail41
