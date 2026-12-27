import Statement

/-! Root-to-root gluing and a disjoint-set decomposition for actual vertex subsets. -/
open SimpleGraph Finset Sum
noncomputable section
namespace Tail41

/-- A finite rooted tree, keeping its vertex type explicit. -/
structure Tree where
  V : Type
  [fin : Fintype V]
  G : SimpleGraph V
  r : V
  tree : G.IsTree

attribute [instance] Tree.fin

namespace Tree

variable (L R : Tree)

/-- One connecting edge, with both component graphs induced on disjoint sides. -/
def edgeRel : L.V ⊕ R.V → L.V ⊕ R.V → Prop
  | inl x, inl y => L.G.Adj x y
  | inr x, inr y => R.G.Adj x y
  | inl x, inr y => x = L.r ∧ y = R.r
  | inr y, inl x => x = L.r ∧ y = R.r

def bridge : SimpleGraph (L.V ⊕ R.V) where
  Adj := edgeRel L R
  symm := ⟨fun
    | inl _, inl _, h => L.G.symm.symm _ _ h
    | inr _, inr _, h => R.G.symm.symm _ _ h
    | inl _, inr _, h => h
    | inr _, inl _, h => h⟩
  loopless := ⟨fun
    | inl _ => L.G.loopless.irrefl _
    | inr _ => R.G.loopless.irrefl _⟩

def embedL : L.G →g bridge L R := ⟨inl, fun h ↦ h⟩
def embedR : R.G →g bridge L R := ⟨inr, fun h ↦ h⟩

theorem central_edge : (bridge L R).Adj (inl L.r) (inr R.r) := ⟨rfl, rfl⟩

theorem connected : (bridge L R).Connected :=
  (connected_iff_exists_forall_reachable _).mpr ⟨inl L.r, fun
    | inl x => (L.tree.connected L.r x).map (embedL L R)
    | inr y => (central_edge L R).reachable.trans
        ((R.tree.connected R.r y).map (embedR L R))⟩

/-- The three possible sources of an edge in the joined graph. -/
def cover : L.G.edgeSet ⊕ R.G.edgeSet ⊕ Unit → (bridge L R).edgeSet
  | inl e => (embedL L R).mapEdgeSet e
  | inr (inl e) => (embedR L R).mapEdgeSet e
  | inr (inr _) => ⟨s(inl L.r, inr R.r), central_edge L R⟩

theorem cover_surjective : Function.Surjective (cover L R) := by
  rintro ⟨e, h⟩
  induction e using Sym2.inductionOn with
  | hf x y =>
    cases x <;> cases y
    case inl.inl x y => exact ⟨inl ⟨s(x,y), h⟩, rfl⟩
    case inr.inr x y => exact ⟨inr (inl ⟨s(x,y), h⟩), rfl⟩
    case inl.inr x y =>
      exact ⟨inr (inr ()), Subtype.ext (congrArg₂ (fun u v ↦ s(inl u,inr v))
        (Eq.symm (show x = L.r from h.1)) (Eq.symm (show y = R.r from h.2)))⟩
    case inr.inl y x =>
      exact ⟨inr (inr ()), Subtype.ext ((congrArg₂ (fun u v ↦ s(inl u,inr v))
        (Eq.symm (show x = L.r from h.1)) (Eq.symm (show y = R.r from h.2))).trans
          (Sym2.eq_swap))⟩

theorem bridge_tree : (bridge L R).IsTree :=
  isTree_iff_connected_and_card.mpr ⟨connected L R,
    le_antisymm (by
      classical
      have h := Nat.card_le_card_of_surjective _ (cover_surjective L R)
      have hL := (isTree_iff_connected_and_card.mp L.tree).2
      have hR := (isTree_iff_connected_and_card.mp R.tree).2
      simp only [Nat.card_sum, Nat.card_unique] at h ⊢
      omega) (connected L R).card_vert_le_card_edgeSet_add_one⟩

/-- Join the two roots by one edge and retain the root on the left. -/
abbrev graft : Tree := ⟨L.V ⊕ R.V, bridge L R, inl L.r, bridge_tree L R⟩

def dot : Tree := ⟨Unit, ⊥, (), IsTree.of_subsingleton⟩

theorem size_graft :
    Fintype.card (graft L R).V = Fintype.card L.V + Fintype.card R.V :=
  Fintype.card_sum

theorem size_dot : Fintype.card dot.V = 1 := Fintype.card_unit

theorem indep_iff {V : Type} (G : SimpleGraph V) (s : Finset V) :
    G.IsIndepSet (s : Set V) ↔ ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y :=
  ⟨fun h _ hx _ hy e ↦ h hx hy e.ne e, fun h _ hx _ hy _ ↦ h _ hx _ hy⟩

/-- The only new incompatibility is choosing both roots. -/
theorem indep_bridge (s : Finset L.V) (t : Finset R.V) :
    (bridge L R).IsIndepSet (↑(s.disjSum t) : Set (L.V ⊕ R.V)) ↔
      L.G.IsIndepSet s ∧ R.G.IsIndepSet t ∧ ¬(L.r ∈ s ∧ R.r ∈ t) := by
  simp only [indep_iff, Sum.forall, inl_mem_disjSum, inr_mem_disjSum, bridge, edgeRel]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h.1 x hx).1, fun y hy ↦ (h.2 y hy).2,
    fun hc ↦ (h.1 _ hc.1).2 _ hc.2 ⟨rfl,rfl⟩⟩,
    fun h ↦ ⟨fun x hx ↦ ⟨h.1 x hx, fun _ hy e ↦ h.2.2 ⟨e.1 ▸ hx, e.2 ▸ hy⟩⟩,
      fun y hy ↦ ⟨fun _ hx e ↦ h.2.2 ⟨e.1 ▸ hx, e.2 ▸ hy⟩, h.2.1 y hy⟩⟩⟩

open scoped Classical

/-- The family of independent sets conditioned by whether the root is chosen. -/
def off := (independent L.G).filter fun s ↦ L.r ∉ s
def on := (independent L.G).filter fun s ↦ L.r ∈ s

variable {U V : Type}

/-- Combine two choices in disjoint vertex types exactly once. -/
def box (s : Finset (Finset U)) (t : Finset (Finset V)) : Finset (Finset (U ⊕ V)) :=
  (s ×ˢ t).map (Finset.sumEquiv.symm.toEquiv.toEmbedding)

theorem mem_box (s : Finset (Finset U)) (t : Finset (Finset V)) (x : Finset U)
    (y : Finset V) : x.disjSum y ∈ box s t ↔ x ∈ s ∧ y ∈ t := by
  simp [box]

theorem mem_independent [Fintype V] (G : SimpleGraph V) (s : Finset V) :
    s ∈ independent G ↔ G.IsIndepSet s := by simp [independent]

theorem mem_off (s : Finset L.V) :
    s ∈ L.off ↔ L.G.IsIndepSet s ∧ L.r ∉ s := by simp [off, mem_independent]

theorem mem_on (s : Finset L.V) :
    s ∈ L.on ↔ L.G.IsIndepSet s ∧ L.r ∈ s := by simp [on, mem_independent]

theorem family_ext {f g : Finset (Finset (U ⊕ V))}
    (h : ∀ (s : Finset U) (t : Finset V), s.disjSum t ∈ f ↔ s.disjSum t ∈ g) :
    f = g :=
  Finset.ext fun u ↦ by simpa only [toLeft_disjSum_toRight] using h u.toLeft u.toRight

theorem off_graft :
    (graft L R).off = box L.off (independent R.G) := by
  refine family_ext fun s t ↦ ?_
  refine (mem_off (graft L R) (s.disjSum t)).trans ?_
  simp only [mem_box, mem_off, mem_independent, graft, indep_bridge, inl_mem_disjSum]
  tauto

theorem on_graft :
    (graft L R).on = box L.on R.off := by
  refine family_ext fun s t ↦ (mem_on (graft L R) (s.disjSum t)).trans ?_
  simp only [mem_box, mem_on, mem_off, graft, indep_bridge, inl_mem_disjSum]
  tauto

theorem decompose : independent L.G = L.off ∪ L.on :=
  Finset.ext fun s ↦ by simp only [mem_independent, mem_union, mem_off, mem_on]; tauto

theorem off_disjoint_on : Disjoint L.off L.on :=
  disjoint_left.mpr fun s hs ht ↦ (L.mem_off s |>.mp hs).2 (L.mem_on s |>.mp ht).2

end Tree
end Tail41
