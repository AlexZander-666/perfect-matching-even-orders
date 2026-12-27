import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sum

/-! The target is stated entirely in terms of actual finite simple graphs and vertex sets. -/

open SimpleGraph Finset
noncomputable section
namespace Tail41

variable {V : Type} [Fintype V]

/-- Every independent vertex set, with no ordering or choice of matching. -/
def independent (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact univ.filter fun s : Finset V ↦ G.IsIndepSet (s : Set V)

/-- Number of independent sets of exactly the indicated cardinality. -/
def a (G : SimpleGraph V) (j : ℕ) : ℕ :=
  ((independent G).filter fun s ↦ s.card = j).card

/-- The required order and the strict failure at the penultimate index. -/
def Witness (m : ℕ) (G : SimpleGraph V) : Prop :=
  Fintype.card V = 2 * m ∧ G.IsTree ∧ (∃ M : G.Subgraph, M.IsPerfectMatching) ∧
    a G (m - 1) ^ 2 < a G (m - 2) * a G m

/-- There is a witness at each order, with no upper limit on m. -/
def Target : Prop :=
  ∀ m : ℕ, 33 ≤ m → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Witness m G

end Tail41
