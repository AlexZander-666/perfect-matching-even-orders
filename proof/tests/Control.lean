import Main

open Tail41

open scoped Classical in
def Plain : Prop :=
  ∀ m : ℕ, 33 ≤ m →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 2*m ∧ G.IsTree ∧ (∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      let c := fun r : ℕ ↦
        ((Finset.univ.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V)).filter
          fun S ↦ S.card = r).card
      c (m-1)^2 < c (m-2)*c m

example : Plain := Tail41.all_orders

example : Triple.value 9 3 4 3 10 = ⟨539217,40398069,3240732154⟩ := by decide +kernel

-- The exact empty state is the shifted product of the two arms.
def emptyPart : Triple :=
  (((Triple.free 4).mul (Triple.branch 9 3)).mul (Triple.branch 9 3)).shift

example : emptyPart = ⟨0,4343056,219553568⟩ := by decide +kernel
