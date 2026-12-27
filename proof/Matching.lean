import Bridge

/-! The matching is constructed along the same grafts used for counting. -/
open SimpleGraph Sum
noncomputable section
namespace Tail41.Tree

/-- A pairing by adjacent vertices. -/
structure Paired (L : Tree) where
  f : L.V → L.V
  inv : Function.Involutive f
  edge : ∀ x, L.G.Adj x (f x)

/-- A pairing on the complement of the root, fixing just the root. -/
structure OpenRoot (L : Tree) where
  f : L.V → L.V
  inv : Function.Involutive f
  fixed : f L.r = L.r
  edge : ∀ x, x ≠ L.r → L.G.Adj x (f x)

variable {L R : Tree}

def Paired.subgraph (P : Paired L) : L.G.Subgraph where
  verts := Set.univ
  Adj x y := y = P.f x
  adj_sub := fun {x _} h ↦ h.symm ▸ P.edge x
  edge_vert := fun _ ↦ Set.mem_univ _
  symm := ⟨fun x _ h ↦ Eq.symm ((congrArg P.f h).trans (P.inv x))⟩

theorem Paired.perfect (P : Paired L) : P.subgraph.IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.mpr fun x ↦ ⟨P.f x, rfl, fun _ h ↦ h⟩

def dotOpen : OpenRoot dot where
  f := id
  inv _ := rfl
  fixed := rfl
  edge := fun _ h ↦ (h rfl).elim

/-- When the right tree is perfectly paired, keep the two old pairings. -/
def OpenRoot.attach (P : OpenRoot L) (Q : Paired R) : OpenRoot (L.graft R) where
  f := Sum.map P.f Q.f
  inv := fun
    | inl x => congrArg inl (P.inv x)
    | inr y => congrArg inr (Q.inv y)
  fixed := congrArg inl P.fixed
  edge := fun
    | inl x, h => P.edge x (fun e ↦ h (congrArg inl e))
    | inr y, _ => Q.edge y

open scoped Classical

/-- When both roots are exposed, match them across the new edge. -/
def mate (P : OpenRoot L) (Q : OpenRoot R) : L.V ⊕ R.V → L.V ⊕ R.V
  | inl x => if x = L.r then inr R.r else inl (P.f x)
  | inr y => if y = R.r then inl L.r else inr (Q.f y)

theorem OpenRoot.ne_root (P : OpenRoot L) {x : L.V} (h : x ≠ L.r) : P.f x ≠ L.r :=
  fun e ↦ h (P.inv.injective (e.trans P.fixed.symm))

theorem mate_inv (P : OpenRoot L) (Q : OpenRoot R) : Function.Involutive (mate P Q)
  | inl x => by
    by_cases h : x = L.r
    · simp [h, mate]
    · simp [mate, h, P.ne_root h, P.inv x]
  | inr y => by
    by_cases h : y = R.r
    · simp [h, mate]
    · simp [mate, h, Q.ne_root h, Q.inv y]

theorem mate_edge (P : OpenRoot L) (Q : OpenRoot R) :
    ∀ z, (bridge L R).Adj z (mate P Q z)
  | inl x => by
    by_cases h : x = L.r
    · simpa [h, mate] using central_edge L R
    · simpa only [mate, if_neg h] using (show
        (bridge L R).Adj (inl x) (inl (P.f x)) from P.edge x h)
  | inr y => by
    by_cases h : y = R.r
    · simpa [h, mate] using (central_edge L R).symm
    · simpa only [mate, if_neg h] using (show
        (bridge L R).Adj (inr y) (inr (Q.f y)) from Q.edge y h)

def OpenRoot.close (P : OpenRoot L) (Q : OpenRoot R) : Paired (L.graft R) :=
  ⟨mate P Q, mate_inv P Q, mate_edge P Q⟩

/-- One root together with n disjoint attached paths of length two. -/
def star : ℕ → Tree
  | 0 => dot
  | n+1 => (star n).graft (dot.graft dot)

def starOpen : ∀ n, OpenRoot (star n)
  | 0 => dotOpen
  | n+1 => (starOpen n).attach (dotOpen.close dotOpen)

/-- The A-pair rooted at U_A, with a paths on V_A. -/
def outer (a : ℕ) := dot.graft (star a)

/-- The B-pair rooted at U_B, with b paths, followed by V_B U_A and the A-pair. -/
def arm (a b : ℕ) := (star b).graft (dot.graft (outer a))

/-- Root V_C, with its two independent arms. On the right, use E,D in place of A,B. -/
def sides (a b d e : ℕ) := (dot.graft (arm a b)).graft (arm e d)

/-- The central root is U_C. All the matching edges are explicit grafts. -/
def family (a b c d e : ℕ) := (star c).graft (sides a b d e)

def armPaired (a b : ℕ) : Paired (arm a b) :=
  (starOpen b).close (dotOpen.attach (dotOpen.close (starOpen a)))

def familyPaired (a b c d e : ℕ) : Paired (family a b c d e) :=
  (starOpen c).close ((dotOpen.attach (armPaired a b)).attach (armPaired e d))

theorem star_size : ∀ n : ℕ, Fintype.card (star n).V = 2 * n + 1
  | 0 => size_dot
  | n+1 => by rw [star, size_graft, star_size n, size_graft, size_dot]; omega

theorem family_size (a b c d e : ℕ) :
    Fintype.card (family a b c d e).V = 2 * (5 + a + b + c + d + e) := by
  unfold family sides arm outer
  repeat first | rw [size_graft] | rw [star_size] | rw [size_dot]
  omega

theorem family_matching (a b c d e : ℕ) :
    ∃ M : (family a b c d e).G.Subgraph, M.IsPerfectMatching :=
  ⟨_, (familyPaired a b c d e).perfect⟩

end Tail41.Tree
