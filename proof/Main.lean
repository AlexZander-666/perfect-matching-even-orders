import Center

/-! The result uses the same finite simple tree in the matching and all three counts. -/
namespace Tail41

open Tail41.Tree Triple

theorem witness_of_value {m a b c d e : ℕ}
    (hm : 5+a+b+c+d+e = m) (h : Breaks (value a b c d e)) :
    Witness m (family a b c d e).G := by
  rw [tree_coefficients, hm] at h
  exact ⟨(family_size a b c d e).trans (congrArg (2 * ·) hm),
    (family a b c d e).tree, family_matching a b c d e, h⟩

/-- Constructive formula for the requested tree as a function of its matching size. -/
def exampleTree (m : ℕ) : Tree :=
  let p := (m-12)/7
  let j := (m-12)%7
  family (left p j) p (p+1) p (right p j)

theorem exampleTree_spec (m : ℕ) (h : 33 ≤ m) : Witness m (exampleTree m).G := by
  let p := (m-12)/7
  let j := (m-12)%7
  have hp : 3 ≤ p := by unfold p; omega
  have hj : j < 7 := by unfold j; omega
  have hm : 12+j+7*p = m := by unfold j p; omega
  exact witness_of_value ((size_formula p j).trans hm) (all_scales hp hj)

/-- Every even order at least 66 admits a tree with a perfect matching and a strict
    failure of the last log-concavity inequality. -/
theorem all_orders : Target := fun m h ↦
  ⟨(exampleTree m).V, (exampleTree m).fin, (exampleTree m).G, exampleTree_spec m h⟩

open scoped Classical in
/-- Expanded form. Every point set has one occurrence in the finite powerset. -/
theorem all_orders_explicit (m : ℕ) (hm : 33 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 2*m ∧ G.IsTree ∧ (∃ M : G.Subgraph, M.IsPerfectMatching) ∧
        let A := fun j : ℕ ↦
          ((Finset.univ.filter fun s : Finset V ↦ G.IsIndepSet (s : Set V)).filter
            fun s ↦ s.card = j).card
        A (m-1)^2 < A (m-2) * A m :=
  all_orders m hm

end Tail41
