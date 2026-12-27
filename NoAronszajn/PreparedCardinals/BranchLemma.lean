module

public import NoAronszajn.MitchellForcing.BinarySequences
public import NoAronszajn.PreparedCardinals.FewAnswers
public import NoAronszajn.PreparedCardinals.Restrictions

/-!
# A branch lemma for uniform comparison

Suppose that we want to force with a partial ordering which is given by a name, and that the forcing
over which it is defined contains Cohen conditions. The second coordinate of a Mitchell-type forcing
is an example. Such a partial ordering is not closed enough to be absorbed by a preparation. It
helps to compare its elements *uniformly*: we say that y extends y' only if this is forced no matter
what the Cohen conditions are. In this way we obtain a forcing with the same conditions and fewer
comparisons, and an elementary embedding lifts to the extension by it. But the branches which we
find in this way belong to the extension by the uniform comparison, and we need branches in the
extension by the true comparison. The branch lemma of this chapter brings them back.

Let us be more precise. Let the partial ordering C project to U, and let two partial orderings of a
set Y be given by names. The *true comparison* is a C-name, and the *uniform comparison* is a
U-name; see `UniformComparison`. Let F be the iteration of C and the uniform comparison, and let P
be the iteration of C and the true comparison. Then F projects to P. Suppose that a system of height
θ with fewer than τ relations is given in V^P, and that in V^F there are pieces of branches, one for
each relation, which together meet all high levels. We say that they cover the system. We are going
to show that there is also a cover in V^P: fewer than θ pieces of branches, each of them for one of
the relations, which together meet all high levels. In short, *covers come back* from V^F to V^P.

**The idea.** Let y₀ and y₁ be two elements of Y which extend y uniformly, and suppose that they
disagree about a branch. Suppose moreover that y₀ and y₁ have a common extension x in the true
sense; this is what makes the disagreement dangerous. Now let U add Cohen subsets of a regular
cardinal κ, and consider one of the new elements of {0,1}. There is an element of Y which is y₀ if
this bit is 0 and y₁ if it is 1, and it extends y uniformly. So the bit chooses between the two
sides. We repeat this along the binary sequences of MitchellForcing/BinarySequences, and obtain a
tree of height κ. At every address of the tree there are two *labels*, one for each bit. They extend
the labels of all earlier addresses on the same path uniformly, and there is one element x which
extends all labels in the true sense. There are θ many paths through the tree, and the labels along
each of them have a uniform lower bound.

Fix a level of the system above all levels which have been used in the tree. Each of the θ many
lower bounds has an extension which decides a node on this level, for one of the relations. There
are fewer than θ possibilities for the relation and the node. So there are two paths for which they
are the same, and by a chain condition we may assume that the two extensions exist over the same
condition of C. Consider the address at which the two paths part. Both labels at this address have
extensions which decide the same node on our level, for the same relation k.

How is this possible? When we chose the labels at this address, we tried to make them disagree about
the relation k, that is, to make them decide incompatible nodes. If this was possible, then we have
a contradiction: both nodes lie below the common node on the higher level, and so they are
compatible. Hence it was impossible, whatever extensions we took. In this case we say that the two
labels are *joined* for k. The point is that two joined labels define a piece of a branch in V^P. It
consists of all nodes which can be decided on both sides. The common node on our level belongs to
this piece. The upshot is that the pieces which are given by all addresses and all relations meet
every high level. There are fewer than θ of them, because there are fewer than θ addresses.

Three points need more care.

* At every address we have to treat all relations at the same time. This is possible if the forcing
  C, together with what stands beside it, leaves few possible answers in the sense of
  PreparedCardinals/FewAnswers. The result is a pair of labels which is *decided*: for every
  relation k and below every condition of the base there is one at which the two labels have decided
  incompatible nodes, on levels below a fixed one, or are joined for k.
* A partial ordering W of the ground model stands beside C, and it is not closed. A disagreement may
  depend on a condition of W, and the conditions which belong to two paths and to the address at
  which they part have to be compatible. Here it helps that the conditions of W have small supports
  (PreparedCardinals/Restrictions). We choose a condition r of W which plays the role of the root of
  a Δ-system. At every place of the tree the labels are decided with the help of conditions of W
  which extend r, and for different places these conditions have no coordinates in common outside of
  r. A condition of W which extends r has fewer than κ coordinates, and so it is compatible with all
  conditions which are used from some place on. We choose two paths which part at such a late place.
* Finally, U is not closed either. It is covered by the product of a closed partial ordering and one
  with a chain condition. At every address we find labels for all members of a maximal antichain of
  the second factor, and we glue them.

The branch lemma is used twice. The first application is a degenerate case: a forcing which is given
by a U-name is forgotten altogether. We regard any two of its elements as equivalent in the true
sense, and then P is nothing but C (`exists_covers_of_fst`). In the second application we pass from
the uniform to the true comparison of a forcing which comes after a preparation
(`exists_covers_of_uniform`).

For coherent choices no tree is needed. The pairs of conditions of F over one condition of P are
covered by a product of a closed partial ordering and one which leaves few possible answers. It
follows that the square of the quotient preserves that the cofinality of θ is at least τ
(`CoverOfBase.squareKeepsCofinality`), and this is what is needed according to
MitchellForcing/LiftingEmbeddings.

## Main definitions

* `PreparedCardinal.UniformComparison`: a uniform and a true comparison.
* `PreparedCardinal.CoverOfBase`: a cover of the base by the product of a closed partial ordering
  and one which leaves few possible answers.
* `PreparedCardinal.Joined`, `PreparedCardinal.joinedPiece`: no extensions of two elements decide
  incompatible nodes; the piece of a branch which they define.
* `PreparedCardinal.Decides`: for every relation, two elements decide incompatible nodes, or they
  are joined.
* `PreparedCardinal.LabelTree`: the tree of labels.

## Main results

* `PreparedCardinal.UniformComparison.of_hasLowerBounds`: a uniform comparison for a name which has
  lower bounds for requests over U.
* `PreparedCardinal.CoverOfBase.squareKeepsCofinality`: the hypothesis for coherent choices.
* `PreparedCardinal.exists_decides`: every pair of elements can be extended to a decided one.
* `PreparedCardinal.exists_root`: the root of a disagreement.
* `PreparedCardinal.exists_covers`: the branch lemma.
* `PreparedCardinal.exists_covers_of_fst`, `PreparedCardinal.exists_covers_of_uniform`: its two
  applications.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty.PreparedCardinal
open Posets Iterations BranchLemmas Pigeonhole BinaryTree
open BV (closed_of_directed)

/-! ### Uniform and true comparison

Let C project to U. In the applications C is the product of U with a partial ordering which presents
a Cohen part. The uniform comparison has to be closed in a strong sense. Let some elements of Y be
requested by the conditions of U, and let x be an element which extends all of them truly, at some
condition c of C. Then there has to be a uniform lower bound y which extends x at c. The reader
should think of the name which is x if c belongs to the generic filter, and which is some other
uniform lower bound if it does not.
-/

section
variable {δ : Cardinal.{u}} {C U Y : Type u} [Preorder C] [Preorder U] {σ : Posets.Projection C U}
    {N : PosetName U Y} {X : PosetName C Y}

/-- Let N be a U-name and X a C-name for a partial ordering of Y, where C projects to U. Say that N
is a uniform comparison for X if y extends y' in the sense of N only if this is true in the sense of
X, and if N is <δ-directed closed in the following strong form. -/
structure UniformComparison (σ : Posets.Projection C U) (N : PosetName U Y) (X : PosetName C Y)
    (δ : Cardinal.{u}) : Prop where
  inf : ℵ₀ ≤ δ
  /-- If y extends y' uniformly, then y extends y'. -/
  isTrue : ∀ {c y y'}, N.le (σ c) y y' → X.le c y y'
  closed : N.IsDirectedClosed δ
  /-- Let fewer than δ elements of Y be requested, and let x be an element which extends them truly
  at the conditions below c. Then the requested elements have a uniform lower bound y which extends
  x at c. -/
  below : ∀ I : Type u, #I < δ → ∀ (f : I → Y) (A : I → U → Prop), KeptByExtensions A →
    N.ForcesDirected f A → ∀ c x, (∀ i, ∀ d ≤ c, A i (σ d) → X.le d x (f i)) →
    ∃ y, (∀ i u, A i u → N.le u y (f i)) ∧ X.le c y x

namespace UniformComparison

section
variable (h : UniformComparison σ N X δ)
include h

/-- If y extends x truly at c, then some z extends x uniformly, and extends y at c. -/
theorem under {c : C} {x y : Y} (l : X.le c y x) : ∃ z, N.ForcedByAll z x ∧ X.le c z y := by
  obtain ⟨z, a, b⟩ := h.below PUnit.{u+1} ((mk_lt_aleph0 _).trans_le h.inf) (fun _ ↦ x)
    (fun _ _ ↦ True) (fun _ _ _ _ h ↦ h) (fun p _ _ _ _ ↦ ⟨p, le_rfl, ⟨⟩, trivial, N.refl _ _,
      N.refl _ _⟩) c y fun _ _ hd _ ↦ X.mono hd l
  exact ⟨z, fun u ↦ a ⟨⟩ u trivial, b⟩

/-- If x extends y uniformly at all conditions, then x extends y. -/
theorem byAll {x y : Y} (l : N.ForcedByAll x y) (c : C) : X.le c x y := h.isTrue (l _)

/-- Let requests be given as in the definition, and suppose that all requested elements extend m
uniformly. Then we may require that the lower bound extends m everywhere. -/
theorem belowAll {I : Type u} (small : #I < δ) {f : I → Y} {A : I → U → Prop}
    (keep : KeptByExtensions A) (act : N.ForcesDirected f A) {m : Y}
    (fm : ∀ i u, A i u → N.le u (f i) m) {c : C} {x : Y} (xm : X.le c x m)
    (xf : ∀ i, ∀ d ≤ c, A i (σ d) → X.le d x (f i)) :
    ∃ y, N.ForcedByAll y m ∧ (∀ i u, A i u → N.le u y (f i)) ∧ X.le c y x :=
  let ⟨y, hy, l⟩ := h.below _ (option_small h.inf small) _ _ keep.option (act.option fm) c x (by
    rintro (_|i) d hd a
    exacts [X.mono hd xm, xf i d hd a])
  ⟨y, fun u ↦ hy none u trivial, fun i ↦ hy (some i), l⟩

/-- Names can be corrected for the true comparison. -/
theorem canCorrectNames : X.CanCorrectNames := fun _ _ _ l ↦
  let ⟨z, a, b⟩ := h.under l; ⟨z, b, h.byAll a⟩

/-- Let x extend b truly at c, and let b extend a uniformly at c. Then b can be replaced by an
element b' which extends a uniformly at all conditions, and x by an element x' which extends x in
the same way, where b' extends b at c, and x' extends b' truly at c. -/
theorem correct {c : C} {x a b : Y} (l : X.le c x b) (k : N.le (σ c) b a) :
    ∃ b' x', N.ForcedByAll b' a ∧ N.le (σ c) b' b ∧ N.ForcedByAll x' x ∧ X.le c x' b' := by
  obtain ⟨b', ha, hb, m⟩ := h.belowAll ((mk_lt_aleph0 _).trans_le h.inf)
    (fun _ _ _ l h ↦ l.trans h) (.single N b (σ c)) (fun _ _ l ↦ N.mono l k)
    (X.trans l (h.isTrue k)) fun _ _ hd _ ↦ X.mono hd l
  obtain ⟨x', hx, n⟩ := h.under m
  exact ⟨b', x', ha, hb ⟨⟩ _ (le_refl (σ c)), hx, n⟩

/-- The projection from the forcing with the uniform comparison to the one with the true comparison.
-/
def toTrue : Posets.Projection (N.pull σ).TwoStep X.TwoStep where
  toFun p := (p.1, p.2)
  mono _ _ l := ⟨l.1, h.isTrue l.2⟩
  lift := by
    rintro ⟨c, a⟩ ⟨c', x⟩ ⟨l, k⟩
    obtain ⟨b, hb, e⟩ := h.under k
    exact ⟨(c', b), ⟨l, hb _⟩, le_rfl, e⟩

/-- The true comparison may be read over a larger base. -/
theorem pull {C' : Type u} [Preorder C'] (e : Posets.Projection C' C) :
    UniformComparison (e.comp σ) N (X.pull e) δ where
  inf := h.inf
  isTrue l := h.isTrue l
  closed := h.closed
  below I small f A hA act c x le :=
    h.below I small f A hA act (e c) x fun i d hd a ↦ X.dense fun r hr ↦ by
      obtain ⟨c', hc, k⟩ := e.lift c r (hr.trans hd)
      exact ⟨e c', k, le i c' hc (hA i (σ.mono (k.trans hr)) a)⟩

/-- Let G be a name over the forcing with the uniform comparison which is forced to be directed
closed. We add G to the uniform comparison, and in the true sense we regard any two conditions of G
as equivalent. This is again a uniform comparison. If we pass to the true comparison, then G is
forgotten. -/
theorem after {Z : Type u} {G : PosetName N.TwoStep Z} (cG : G.IsDirectedClosed δ) :
    UniformComparison σ (twoStep N G) (X.prodName (.allEquivalent C Z)) δ where
  inf := h.inf
  isTrue l := ⟨h.isTrue l.1, trivial⟩
  closed := h.closed.after cG
  below I small f A hA act c x le := by
    obtain ⟨y, hy, yx⟩ := h.below I small (fun i ↦ (f i).1) A hA (fun u i j a b ↦ by
      obtain ⟨v, hv, k, hk, e, e'⟩ := act u i j a b
      exact ⟨v, hv, k, hk, e.1, e'.1⟩) c x.1 fun i d hd a ↦ (le i d hd a).1
    obtain ⟨z, hz⟩ := cG I small (fun i ↦ (f i).2) (fun i v ↦ A i v.1 ∧ N.le v.1 v.2 y)
      (fun i _ _ l a ↦ ⟨hA i l.1 a.1, N.trans l.2 (N.mono l.1 a.2)⟩) (fun v i j a b ↦ by
      obtain ⟨u, hu, k, hk, e, e'⟩ := act v.1 i j a.1 b.1
      have m := N.mono hu a.2
      have l : (show N.TwoStep from (u, v.2)) ≤ (u, (f k).1) := ⟨le_rfl, N.trans m (hy k u hk)⟩
      exact ⟨(u, v.2), ⟨hu, N.refl _ _⟩, k, ⟨hk, m⟩, G.mono l e.2, G.mono l e'.2⟩)
    exact ⟨(y, z), fun i u a ↦ ⟨hy i u a, hz i (u, y) ⟨a, N.refl _ _⟩⟩, yx, trivial⟩

end

/-- The typical example. Suppose that the C-name Q has lower bounds for requests which depend on U
only. We say that y extends y' uniformly at u if this is forced by all conditions of C which project
below u. This is a uniform comparison for Q. -/
theorem of_hasLowerBounds [OrderTop C] {Q : PosetName C Y} (inf : ℵ₀ ≤ δ)
    (bounds : HasLowerBounds δ σ Q) [Nonempty Y] :
    UniformComparison σ (LaterName.uniformAlong Q σ) Q δ where
  inf := inf
  isTrue l := l _ le_rfl
  closed I small f A hA act := by
    obtain ⟨w, hw, _⟩ := bounds False ⊤ ⊤ le_rfl I small f A hA (fun c _ i j a b ↦ by
      obtain ⟨u, hu, k, hk, e, e'⟩ := act (σ c) i j a b
      obtain ⟨d, hd, du⟩ := σ.lift c u hu
      exact ⟨d, hd, k, hA k du hk, e d du, e' d du⟩) (Classical.arbitrary Y) False.elim
    exact ⟨w, fun i u a c hc ↦ hw c le_top i (hA i hc a)⟩
  below I small f A hA act c x le := by
    obtain ⟨w, hw, wx⟩ := bounds True ⊤ c le_top I small f A hA (fun c _ i j a b ↦ by
      obtain ⟨u, hu, k, hk, e, e'⟩ := act (σ c) i j a b
      obtain ⟨d, hd, du⟩ := σ.lift c u hu
      exact ⟨d, hd, k, hA k du hk, e d du, e' d du⟩) x fun _ d hd i a ↦
        ⟨fun _ ↦ le i d hd a, False.elim⟩
    exact ⟨w, fun i u a c hc ↦ hw c le_top i (hA i hc a), wx trivial⟩

/-- If a U-name is forced to be directed closed, then it is a uniform comparison for the name in
which any two elements are equivalent. -/
theorem allEquivalent (inf : ℵ₀ ≤ δ) (closed : N.IsDirectedClosed δ) :
    UniformComparison σ N (.allEquivalent C Y) δ where
  inf := inf
  isTrue _ := trivial
  closed := closed
  below I small f A hA act _ _ _ := (closed I small f A hA act).imp fun _ hy ↦ ⟨hy, trivial⟩

end UniformComparison

end

/-! ### Pairs of conditions

Let B be a partial ordering which projects to C, and let F and P be the iterations of B with the
uniform and with the true comparison. We consider the pairs of conditions of F over one condition of
P. They consist of a condition of B, two elements a and a' of Y, and an element x which extends both
of them truly. We want to know that there are few possible answers to questions about such pairs. So
let B be covered by the product of a <τ-closed partial ordering J and a partial ordering L which
leaves few possible answers. We would like to choose x, a and a' without looking at the condition in
L. In the applications this is possible: x extends a and a' at the greatest condition of C which
belongs to the given element of J (`CoverOfBase.top`). These triples, together with the elements of
J, form a <τ-closed partial ordering, and its product with L covers the pairs of conditions.
-/

section
variable {δ τ : Cardinal.{u}} {B C U Y J L : Type u} [Preorder B] [Preorder C] [Preorder U]
    [Preorder J] [Preorder L] {σ : Posets.Projection C U} {see : Posets.Projection B C}
    {N : PosetName U Y} {X : PosetName C Y}

/-- A cover of B by the product of a <τ-closed partial ordering J and a partial ordering L which
leaves few possible answers. Here B projects to C, and C projects to U. For every j ∈ J there is a
condition `top j` of C such that the image of a pair (j,l) in C is the greatest condition which lies
below `top j` and whose image in U lies below the image of (j,l). -/
structure CoverOfBase (σ : Posets.Projection C U) (see : Posets.Projection B C) (τ : Cardinal.{u})
    (J L : Type u) [Preorder J] [Preorder L] where
  map : Posets.Projection (J × L) B
  onto : map.HasDenseImage
  closed : IsLtClosed τ J
  few : LeavesFewAnswers τ L
  top : J → C
  top_mono : Monotone top
  le_top : ∀ v, see (map v) ≤ top v.1
  greatest : ∀ {v c}, c ≤ top v.1 → σ c ≤ σ (see (map v)) → c ≤ see (map v)

namespace CoverOfBase
variable (D : CoverOfBase σ see τ J L)

variable (N X) in
/-- An element j of J with two elements a and a' of Y, and with an element x which extends both of
them truly at `top j`. -/
abbrev Pairs := {e : J × X.TermForcing × N.TermForcing × N.TermForcing //
  X.le (D.top e.1) e.2.1.val e.2.2.1.val ∧ X.le (D.top e.1) e.2.1.val e.2.2.2.val}

variable (h : UniformComparison σ N X δ)

include h in
/-- Let two families of fewer than δ elements be requested, by the same conditions, and let x be an
element which extends all of them truly. Then there are uniform lower bounds for the two families
which have a common extension below x. -/
theorem exists_pair (y : J) (x : Y) {I : Type u} (small : #I < δ) (f f' : I → Y)
    (A : I → U → Prop) (hA : KeptByExtensions A) (act : N.ForcesDirected f A)
    (act' : N.ForcesDirected f' A)
    (le : ∀ i, ∀ c ≤ D.top y, A i (σ c) → X.le c x (f i) ∧ X.le c x (f' i)) :
    ∃ e : D.Pairs N X, e.val.1 = y ∧ N.ForcedByAll e.val.2.1.val x ∧
      (∀ i u, A i u → N.le u e.val.2.2.1.val (f i)) ∧
      ∀ i u, A i u → N.le u e.val.2.2.2.val (f' i) := by
  obtain ⟨p, hp, l⟩ := h.below I small f A hA act (D.top y) x fun i c hc a ↦ (le i c hc a).1
  obtain ⟨x₁, h₁, k₁⟩ := h.under l
  obtain ⟨p', hp', l'⟩ := h.below I small f' A hA act' (D.top y) x₁ fun i c hc a ↦
    X.trans (h.byAll h₁ c) (le i c hc a).2
  obtain ⟨x₂, h₂, k₂⟩ := h.under l'
  exact ⟨⟨(y, ⟨x₂⟩, ⟨p⟩, ⟨p'⟩), X.trans (h.byAll h₂ _) k₁, k₂⟩, rfl,
    fun u ↦ N.trans (h₂ u) (h₁ u), hp, hp'⟩

include h in
/-- The partial ordering of these pairs is <τ-closed. -/
theorem pairs_closed (le : τ ≤ δ) (cX : IsLtClosed τ X.TermForcing) :
    IsLtClosed τ (D.Pairs N X) := by
  rw [isLtClosed_iff]
  intro I _ _ _ hI f hf
  obtain ⟨y, hy⟩ := isLtClosed_iff.mp D.closed I hI (fun i ↦ (f i).val.1) fun i j l ↦ (hf l).1
  obtain ⟨x, hx⟩ := isLtClosed_iff.mp cX I hI (fun i ↦ (f i).val.2.1) fun i j l ↦ (hf l).2.1
  have act (g : I → N.TermForcing) (hg : Antitone g) :
      N.ForcesDirected (fun i ↦ (g i).val) (fun _ _ ↦ True) := fun p i j _ _ ↦
    ⟨p, le_rfl, max i j, trivial, hg (le_max_left i j) p, hg (le_max_right i j) p⟩
  obtain ⟨e, e₁, e₂, e₃, e₄⟩ := D.exists_pair h y x.val (hI.trans_le le)
    (fun i ↦ (f i).val.2.2.1.val) (fun i ↦ (f i).val.2.2.2.val) (fun _ _ ↦ True)
    (fun _ _ _ _ h ↦ h) (act _ fun i j l ↦ (hf l).2.2.1) (act _ fun i j l ↦ (hf l).2.2.2)
    fun i c hc _ ↦
      have l := hc.trans (D.top_mono (hy i))
      ⟨X.trans (hx i c) (X.mono l (f i).property.1), X.trans (hx i c) (X.mono l (f i).property.2)⟩
  exact ⟨e, fun i ↦ ⟨e₁.le.trans (hy i), fun c ↦ X.trans (h.byAll e₂ c) (hx i c),
    fun u ↦ e₃ i u trivial, fun u ↦ e₄ i u trivial⟩⟩

/-- For the projection from the uniform to the true comparison, the partial ordering of the pairs of
conditions over one condition is covered by the product of `Pairs` with L. -/
def pairMap : Posets.Projection (D.Pairs N X × L) (PairsOver (h.pull see).toTrue) where
  toFun e :=
    let b := D.map (e.1.val.1, e.2)
    have l := D.le_top (e.1.val.1, e.2)
    ⟨(((b, e.1.val.2.1.val) : (X.pull see).TwoStep),
      ((b, e.1.val.2.2.1.val) : (N.pull (see.comp σ)).TwoStep),
      ((b, e.1.val.2.2.2.val) : (N.pull (see.comp σ)).TwoStep)),
      ⟨le_rfl, X.mono l e.1.property.1⟩, ⟨le_rfl, X.mono l e.1.property.2⟩⟩
  mono e e' l :=
    have m := D.map.mono (show (e.1.val.1, e.2) ≤ (e'.1.val.1, e'.2) from ⟨l.1.1, l.2⟩)
    ⟨⟨m, l.1.2.1 _⟩, ⟨m, l.1.2.2.1 _⟩, m, l.1.2.2.2 _⟩
  lift := by
    rintro ⟨⟨⟨y, x, a, a'⟩, he⟩, l⟩ ⟨⟨⟨c, x'⟩, ⟨cf, af⟩, ⟨cg, ag⟩⟩, ⟨f₁, f₂⟩, ⟨g₁, g₂⟩⟩
      ⟨⟨p₁, p₂⟩, ⟨_, q₂⟩, ⟨_, r₂⟩⟩
    obtain ⟨⟨y₂, l₂⟩, ⟨k₁, k₂⟩, m₁⟩ := D.map.lift (y, l) c p₁
    have m := see.mono m₁
    let d := see (D.map (y₂, l₂))
    -- We first extend x, and then a and a' at the same time. The new elements extend a and a'
    -- everywhere, and the given extensions of a and a' at the condition d.
    obtain ⟨x₁, h₁, h₁'⟩ := h.under (X.mono m p₂ : X.le d x' x.val)
    have act {a af : Y} (l : N.le (σ d) af a) :=
      (PosetName.ForcesDirected.single N af (σ d)).option fun _ _ h ↦ N.mono h l
    obtain ⟨⟨⟨y₃, x₃, b, b'⟩, hb⟩, e₁, e₂, e₃, e₄⟩ := D.exists_pair h y₂ x₁
      ((mk_lt_aleph0 _).trans_le h.inf) _ _ _ (KeptByExtensions.option fun _ _ _ l h ↦ l.trans h)
      (act (N.mono (σ.mono (see.mono (m₁.trans f₁))) q₂))
      (act (N.mono (σ.mono (see.mono (m₁.trans g₁))) r₂)) (by
        rintro (_|_) e he' o
        · have l := he'.trans (D.top_mono k₁)
          exact ⟨X.trans (h.byAll h₁ e) (X.mono l he.1), X.trans (h.byAll h₁ e) (X.mono l he.2)⟩
        have l := D.greatest he' o
        exact ⟨X.mono l (X.trans h₁' (X.mono m f₂)), X.mono l (X.trans h₁' (X.mono m g₂))⟩)
    subst e₁
    exact ⟨(⟨(_, x₃, b, b'), hb⟩, l₂),
      ⟨⟨k₁, fun c ↦ h.byAll (fun u ↦ N.trans (e₂ u) (h₁ u)) c, fun u ↦ e₃ none u trivial,
        fun u ↦ e₄ none u trivial⟩, k₂⟩, ⟨m₁, X.trans (h.byAll e₂ d) h₁'⟩,
      ⟨m₁.trans f₁, e₃ (some ⟨⟩) _ (le_refl (σ d))⟩, m₁.trans g₁, e₄ (some ⟨⟩) _ (le_refl (σ d))⟩

/-- The image of this projection is dense. -/
theorem pairMap_onto : (D.pairMap h).HasDenseImage := by
  rintro ⟨⟨⟨c, x'⟩, ⟨cf, af⟩, ⟨cg, ag⟩⟩, ⟨f₁, f₂⟩, ⟨g₁, g₂⟩⟩
  obtain ⟨⟨y₂, l₂⟩, m₁⟩ := D.onto c
  have m := see.mono m₁
  obtain ⟨⟨⟨y₃, x₃, b, b'⟩, hb⟩, e₁, e₂, e₃, e₄⟩ := D.exists_pair h y₂ x'
    ((mk_lt_aleph0 _).trans_le h.inf) _ _ _ (fun _ _ _ l h ↦ l.trans h)
    (.single N af (σ (see (D.map (y₂, l₂))))) (.single N ag _) fun _ e he o ↦
      have l := D.greatest he o
      ⟨X.mono l (X.mono m f₂), X.mono l (X.mono m g₂)⟩
  subst e₁
  exact ⟨(⟨(_, x₃, b, b'), hb⟩, l₂), ⟨m₁, h.byAll e₂ _⟩,
    ⟨m₁.trans f₁, e₃ ⟨⟩ _ le_rfl⟩, m₁.trans g₁, e₄ ⟨⟩ _ le_rfl⟩

include D in
/-- Let F be the forcing with the uniform comparison and P the one with the true comparison, and let
F' add to F a forcing G, for which names can be corrected, and a partial ordering E of the ground
model. If the term forcings for the true comparison and for G are <τ-closed, and if L × E × E leaves
few possible answers, then the square of the quotient F'/P preserves that the cofinality of θ is at
least τ. -/
theorem squareKeepsCofinality {θ : Cardinal.{u}} {Z E : Type u} [Preorder E] (le : τ ≤ δ)
    (cX : IsLtClosed τ X.TermForcing) (reg : θ.IsRegular) (lt : τ ≤ θ)
    (G : PosetName (N.pull (see.comp σ)).TwoStep Z) (cor : G.CanCorrectNames)
    (cG : IsLtClosed τ G.TermForcing) (few : LeavesFewAnswers τ (L × (E × E))) :
    SquareKeepsCofinality ((G.prodName (.ofGround _ E)).fst.comp (h.pull see).toTrue) τ θ := by
  let Ω : Posets.Projection ((D.Pairs N X × (G.TermForcing × G.TermForcing)) × (L × (E × E)))
      (PairsOver ((G.prodName (PosetName.ofGround _ E)).fst.comp (h.pull see).toTrue)) := {
    toFun e :=
      let v := D.pairMap h (e.1.1, e.2.1)
      ⟨(v.val.1, (v.val.2.1, (e.1.2.1.val, e.2.2.1)), (v.val.2.2, (e.1.2.2.val, e.2.2.2))),
        v.property⟩
    mono e e' l :=
      have m := (D.pairMap h).mono (Prod.mk_le_mk.mpr ⟨l.1.1, l.2.1⟩)
      ⟨m.1, ⟨m.2.1, l.1.2.1 _, l.2.2.1⟩, m.2.2, l.1.2.2 _, l.2.2.2⟩
    lift := by
      rintro ⟨⟨e, z, z'⟩, l, o, o'⟩ ⟨⟨p, ⟨f, y, q⟩, ⟨g, y', q'⟩⟩, hf, hg⟩
        ⟨h₁, ⟨h₂, h₃, h₄⟩, h₅, h₆, h₇⟩
      obtain ⟨⟨e', l'⟩, ⟨k₁, k₂⟩, m₁, m₂, m₃⟩ :=
        (D.pairMap h).lift (e, l) ⟨(p, f, g), hf, hg⟩ ⟨h₁, h₂, h₅⟩
      obtain ⟨x, x₁, x₂⟩ := cor _ _ _ (G.mono m₂ h₃)
      obtain ⟨x', x₃, x₄⟩ := cor _ _ _ (G.mono m₃ h₆)
      exact ⟨((e', (⟨x⟩, ⟨x'⟩)), (l', (q, q'))), ⟨⟨k₁, x₂, x₄⟩, k₂, h₄, h₇⟩, m₁,
        ⟨m₂, x₁, le_rfl⟩, m₃, x₃, le_rfl⟩ }
  refine .of_cover Ω ?_ (closed_prod (D.pairs_closed h le cX) (closed_prod cG cG)) few reg lt
  rintro ⟨⟨p, ⟨f, y, q⟩, ⟨g, y', q'⟩⟩, hf, hg⟩
  obtain ⟨⟨e, l⟩, m₁, m₂, m₃⟩ := D.pairMap_onto h ⟨(p, f, g), hf, hg⟩
  exact ⟨((e, (⟨y⟩, ⟨y'⟩)), (l, (q, q'))), m₁, ⟨m₂, G.refl _ _, le_rfl⟩, m₃, G.refl _ _, le_rfl⟩

end CoverOfBase

end

/-! ### Decided pairs

Let a system in V^P be given, with relations k ∈ K, and let pieces of branches in V^F be given for
them. We consider a pair of conditions of F over one condition of P. For a relation k there are two
possibilities. Either the pair can be extended in such a way that its two sides decide incompatible
nodes. Or this is impossible, and then we say that the pair is *joined* for k. In this case the
nodes which can be decided on both sides form a piece of a branch in V^P. For otherwise there would
be two incompatible nodes among them, and we could let one side decide the first node, and the other
side the second one.

We say that a pair is *settled* for k if its two sides have decided incompatible nodes already, on
levels up to a given one, or if it is joined for k. In this section we show that any two elements a
and a' of Y which have a common extension can be extended to two elements which are *decided*: below
every condition of the base, and for every relation, there is a condition at which the pair is
settled. The bound for the levels does not depend on the relation. This is where we use that there
are few possible answers.
-/

section
variable {δ θ : Cardinal.{u}} {C U Y K V : Type u} [Preorder C] [Preorder U]
    {σ : Posets.Projection C U} {N : PosetName U Y} {X : PosetName C Y}
    (h : UniformComparison σ N X δ) {T : K → IncompatibleNodes X.TwoStep θ V}
    {u₀ : (N.pull σ).TwoStep} (S : ∀ k, BranchPiece (h.toTrue.pull (T k)) u₀)

/-- The two sides of the pair v decide incompatible nodes on levels up to i, for the relation k. -/
def Crosses (k : K) (v : PairsOver h.toTrue) (i : Idx θ) : Prop :=
  (S k).Cross v.val.2.1 v.val.2.2 v.val.1 i

/-- No extension of the pair decides incompatible nodes for the relation k. -/
def Joined (k : K) (v : PairsOver h.toTrue) : Prop := ∀ w ≤ v, ∀ i, ¬Crosses h S k w i

/-- The pair is settled for the relation k: its two sides decide incompatible nodes on levels up to
i, or it is joined. -/
def IsSettled (k : K) (v : PairsOver h.toTrue) (i : Idx θ) : Prop :=
  Crosses h S k v i ∨ Joined h S k v

variable {h S}

/-- If the two sides decide incompatible nodes, then the same is true for all extensions. -/
theorem Crosses.mono {k : K} {v w : PairsOver h.toTrue} {i j : Idx θ} (l : w ≤ v) (ij : i ≤ j) :
    Crosses h S k v i → Crosses h S k w j :=
  fun ⟨x, y, hx, hy, bad, r, s⟩ ↦
    ⟨x, y, hx.trans ij, hy.trans ij, (T k).keep l.1 bad, (S k).mono l.2.1 r, (S k).mono l.2.2 s⟩

/-- Extensions of a settled pair are settled. -/
theorem IsSettled.mono {k : K} {v w : PairsOver h.toTrue} {i j : Idx θ} (l : w ≤ v) (ij : i ≤ j) :
    IsSettled h S k v i → IsSettled h S k w j :=
  Or.imp (.mono l ij) fun g _ hu ↦ g _ (hu.trans l)

variable (h) in
/-- The pair of conditions which consists of a and a', with a common extension y at c. -/
def pairAt {c : C} {y a a' : Y} (l : X.le c y a) (l' : X.le c y a') : PairsOver h.toTrue :=
  ⟨(((c, y) : X.TwoStep), ((c, a) : (N.pull σ).TwoStep), ((c, a') : (N.pull σ).TwoStep)),
    ⟨le_rfl, l⟩, ⟨le_rfl, l'⟩⟩

/-- If the elements are extended, then so is the pair. -/
theorem pairAt_mono {c d : C} {y y' a a' b b' : Y} {l : X.le c y a} {l' : X.le c y a'}
    {m : X.le d y' b} {m' : X.le d y' b'} (dc : d ≤ c) (hy : X.le d y' y) (ha : N.le (σ d) b a)
    (ha' : N.le (σ d) b' a') : pairAt h m m' ≤ pairAt h l l' :=
  ⟨⟨dc, hy⟩, ⟨dc, ha⟩, dc, ha'⟩

variable (h S)

/-- The elements a and a' with the common extension y are decided at c: for every relation, below
every extension of c there is a condition at which this pair is settled, with the bound i for the
levels. -/
def Decides (c : C) (a a' y : Y) (i : Idx θ) : Prop :=
  ∀ d ≤ c, ∀ k, ∃ e ≤ d, ∃ (l : X.le e y a) (l' : X.le e y a'), IsSettled h S k (pairAt h l l') i

/-- Every pair of elements with a common extension can be extended to a decided one. -/
def CanDecide : Prop :=
  ∀ {c y a a'}, X.le c y a → X.le c y a' → ∃ d ≤ c, ∃ b b' x i, N.ForcedByAll b a ∧
    N.ForcedByAll b' a' ∧ X.le d x y ∧ X.le d x b ∧ X.le d x b' ∧ Decides h S d b b' x i

variable {h S}

/-- If two elements are decided, then so are their extensions. -/
theorem Decides.mono {c d : C} {y y' a a' b b' : Y} {i j : Idx θ} (g : Decides h S c a a' y i)
    (dc : d ≤ c) (ha : N.le (σ d) b a) (ha' : N.le (σ d) b' a') (hy : X.le d y' y)
    (l : X.le d y' b) (l' : X.le d y' b') (ij : i ≤ j) : Decides h S d b b' y' j := by
  intro e he k
  obtain ⟨f, hf, m, m', s⟩ := g e (he.trans dc) k
  have fd := hf.trans he
  exact ⟨f, hf, X.mono fd l, X.mono fd l', s.mono (pairAt_mono le_rfl (X.mono fd hy)
    (N.mono (σ.mono fd) ha) (N.mono (σ.mono fd) ha')) ij⟩

/-- Let fewer than τ relations be given, let the base be covered as above, and let the term forcing
for the true comparison be <τ-closed. Then every pair of elements with a common extension can be
extended to a decided one. -/
theorem exists_decides {τ : Cardinal.{u}} {B J L : Type u} [Preorder B] [Preorder J] [Preorder L]
    {see : Posets.Projection B C} (D : CoverOfBase σ see τ J L) (h : UniformComparison σ N X δ)
    (le : τ ≤ δ) (cX : IsLtClosed τ X.TermForcing) (reg : θ.IsRegular) (lt : τ ≤ θ) (few : #K < τ)
    {T : K → IncompatibleNodes (X.pull see).TwoStep θ V} {u₀ : (N.pull (see.comp σ)).TwoStep}
    (S : ∀ k, BranchPiece ((h.pull see).toTrue.pull (T k)) u₀) : CanDecide (h.pull see) S := by
  intro c y a a' l l'
  obtain ⟨⟨e₀, m₀⟩, h₀⟩ := D.pairMap_onto h (pairAt (h.pull see) l l')
  -- For every relation we ask up to which level the two sides decide incompatible nodes, or whether
  -- they never do so. These are fewer than τ questions about the pairs.
  let G (e : D.Pairs N X) (m : L) (k : K) (i : Option (Idx θ)) : Prop :=
    i.elim (Joined (h.pull see) S k (D.pairMap h (e, m)))
      (Crosses (h.pull see) S k (D.pairMap h (e, m)))
  have mono {e e' m m' k i} (he : e' ≤ e) (hm : m' ≤ m) (g : G e m k i) : G e' m' k i := by
    have k := (D.pairMap h).mono (show (e', m') ≤ (e, m) from ⟨he, hm⟩)
    cases i with
    | none => exact fun v hv ↦ g v (hv.trans k)
    | some i => exact Crosses.mono k le_rfl g
  obtain ⟨e, he, m, hm, A, small, wit⟩ := D.few _ (D.pairs_closed h le cX) K (Option (Idx θ)) few G
    mono e₀ m₀
  obtain ⟨n₀⟩ : Nonempty (Idx θ) := mk_ne_zero_iff.mp (by rw [mk_ord_toType]; exact reg.pos.ne')
  obtain ⟨i, hi⟩ := exists_strict_bound reg (small.trans_le lt) fun x : A ↦ x.val.getD n₀
  obtain ⟨⟨dc, xy⟩, ⟨_, ba⟩, _, ba'⟩ :=
    ((D.pairMap h).mono (show (e, m) ≤ (e₀, m₀) from ⟨he, hm⟩)).trans h₀
  let b₀ := D.map (e.val.1, m)
  have top (v : J × L) (hv : v.1 ≤ e.val.1) : see (D.map v) ≤ D.top e.val.1 :=
    (D.le_top v).trans (D.top_mono hv)
  have dec : Decides (h.pull see) S b₀ e.val.2.2.1.val e.val.2.2.2.val e.val.2.1.val i := by
    intro d hd k
    obtain ⟨⟨y₂, m₂⟩, ⟨k₁, k₂⟩, l₂⟩ := D.map.lift (e.val.1, m) d hd
    -- Below (e,m₂) no incompatible nodes are decided, or there is an answer in A.
    obtain ⟨m₃, k₃, t⟩ : ∃ m₃ ≤ m₂, IsSettled (h.pull see) S k (D.pairMap h (e, m₃)) i := by
      by_cases j : Joined (h.pull see) S k (D.pairMap h (e, m₂))
      · exact ⟨m₂, le_rfl, .inr j⟩
      unfold Joined at j
      push Not at j
      obtain ⟨w, hw, i', cr⟩ := j
      obtain ⟨⟨e', m'⟩, ⟨q₁, q₂⟩, q₃⟩ := (D.pairMap h).lift _ _ hw
      obtain ⟨m₃, k₃, i₃, mem, g⟩ :=
        wit e' q₁ m' (q₂.trans k₂) k (some i') (Crosses.mono q₃ le_rfl cr)
      refine ⟨m₃, k₃.trans q₂, ?_⟩
      cases i₃ with
      | none => exact .inr g
      | some i₃ => exact .inl (Crosses.mono le_rfl (hi ⟨_, mem⟩).le g)
    have l₄ := D.map.mono (show (y₂, m₃) ≤ (e.val.1, m₃) from ⟨k₁, le_rfl⟩)
    exact ⟨_, (D.map.mono (show (y₂, m₃) ≤ (y₂, m₂) from ⟨le_rfl, k₃⟩)).trans l₂,
      X.mono (top _ k₁) e.property.1, X.mono (top _ k₁) e.property.2,
      IsSettled.mono (v := D.pairMap h (e, m₃)) ⟨⟨l₄, X.refl _ _⟩, ⟨l₄, N.refl _ _⟩, l₄,
        N.refl _ _⟩ le_rfl t⟩
  -- The new elements extend a and a' at one condition only. We correct them.
  have h' := h.pull see
  obtain ⟨b, x, hb, ub, hx, xb⟩ := h'.correct (X.mono (top (_, m) le_rfl) e.property.1) ba
  obtain ⟨b', x', hb', ub', hx', xb'⟩ :=
    h'.correct (X.trans (h'.byAll hx b₀) (X.mono (top (_, m) le_rfl) e.property.2)) ba'
  have xx := X.trans (h'.byAll hx' b₀) (h'.byAll hx b₀)
  have xb := X.trans (h'.byAll hx' b₀) xb
  exact ⟨_, dc, b, b', x', i, hb, hb', X.trans xx xy, xb, xb',
    dec.mono le_rfl ub ub' xx xb xb' le_rfl⟩

variable (h S)

/-- Two elements a and a' of Y define a piece of a branch for the relation k in the extension by the
true comparison. A condition (c,y) puts a node into this piece if a and a' with the common extension
y are joined at c, and if the node is decided by an extension of a and by an extension of a', where
y extends both of them. -/
def joinedPiece (k : K) (a a' : Y) (p : X.TwoStep) : BranchPiece (T k) p where
  read q d := ∃ (l : X.le q.1 q.2 a) (l' : X.le q.1 q.2 a'), Joined h S k (pairAt h l l') ∧
    (∃ b, N.le (σ q.1) b a ∧ X.le q.1 q.2 b ∧ (S k).read (q.1, b) d) ∧
    ∃ b, N.le (σ q.1) b a' ∧ X.le q.1 q.2 b ∧ (S k).read (q.1, b) d
  mono := by
    rintro ⟨c, y⟩ ⟨c', y'⟩ d ⟨hc, hy⟩ ⟨l, l', g, ⟨b, m, n, r⟩, b', m', n', r'⟩
    have up {z : Y} (e : X.le c y z) : X.le c' y' z := X.trans hy (X.mono hc e)
    exact ⟨up l, up l', fun v hv ↦ g v (hv.trans (pairAt_mono hc hy (N.refl _ _) (N.refl _ _))),
      ⟨b, N.mono (σ.mono hc) m, up n, (S k).mono (p := (c, b)) ⟨hc, N.refl _ _⟩ r⟩,
      b', N.mono (σ.mono hc) m', up n', (S k).mono (p := (c, b')) ⟨hc, N.refl _ _⟩ r'⟩
  ok := by
    rintro ⟨c, y⟩ d d' _ ⟨l, l', g, ⟨b, m, n, r⟩, _⟩ ⟨_, _, _, _, b', m', n', r'⟩ bad
    exact g (pairAt h n n') (pairAt_mono le_rfl (X.refl _ _) m m') (max d.1 d'.1)
      ⟨d, d', le_max_left _ _, le_max_right _ _, bad, r, r'⟩

end

/-! ### The root of a disagreement

Let W be a partial ordering whose conditions have restrictions to small sets of coordinates. Suppose
that two extensions of any element j can be made to *disagree*, at some condition c of C and with
the help of some condition w of W. We cannot expect that one w is sufficient for all pairs. But by
an argument of the kind which gives us Δ-systems there is a *root* r: we may always choose w such
that its restriction to some large set of coordinates is r.

Suppose that this is wrong. Then every r can be excluded below suitable extensions, from some small
set of coordinates on. By the chain condition for C and the closure of the partial ordering of the j
we can treat all restrictions to a given set β at the same time, since there are fewer than θ of
them. We repeat this κ many times, and we obtain an element j and κ many intervals [β,γ) of
coordinates, one above the other, such that all restrictions to β are excluded from γ on. Now take a
disagreement of two extensions of j, with the help of w. As w has fewer than κ coordinates, it
misses one of the intervals. So its restriction to γ is equal to its restriction to β, and this has
been excluded.
-/

section
variable {θ κ : Cardinal.{u}} {C J W : Type u} [Preorder C] [Preorder J] [Preorder W]
    (R : Restrictions W θ κ) (P : C → J → J → W → Prop)

/-- We read P c a a' w as "a and a' disagree at c, with the help of w". Say that r is excluded below
(c,j) from β on if two extensions of j never disagree below c with the help of a condition whose
restriction to some γ ⊇ β is r. -/
def IsExcluded (c : C) (j : J) (r : W) (β : R.SmallSet) : Prop :=
  ∀ γ ≥ β, ∀ c' ≤ c, ∀ a ≤ j, ∀ a' ≤ j, ∀ w, R.cut γ w = r → ¬P c' a a' w

variable {P}

/-- If there are disagreements below all extensions of (c₀,j₀), then there is a root r: for some
extension (c,j) of (c₀,j₀), the condition r is not excluded below any extension of (c,j). -/
theorem exists_root (reg : θ.IsRegular) (small : κ < θ) (cc : ChainCondition θ C)
    (cl : IsLtClosed θ J) (mono : ∀ {c c' a a' w}, c' ≤ c → P c a a' w → P c' a a' w) (c₀ : C)
    (j₀ : J) (split : ∀ c ≤ c₀, ∀ j ≤ j₀, ∃ c' ≤ c, ∃ a ≤ j, ∃ a' ≤ j, ∃ w, P c' a a' w) :
    ∃ c ≤ c₀, ∃ j ≤ j₀, ∃ r, ∀ c' ≤ c, ∀ j' ≤ j, ∀ β, ¬IsExcluded R P c' j' r β := by
  -- Towards a contradiction, suppose that every r can be excluded below suitable extensions. Claim.
  -- Given j and β there are j' ≤ j and γ ⊇ β such that all restrictions to β are excluded from γ
  -- on, for densely many conditions below c₀.
  by_contra! bad
  have kill (j : J) (hj : j ≤ j₀) (β : R.SmallSet) : ∃ j' ≤ j, ∃ γ ≥ β, ∀ c ≤ c₀, ∀ w, ∃ c' ≤ c,
      IsExcluded R P c' j' (R.cut β w) γ := by
    obtain ⟨k, hk, A, few, g⟩ := exists_few_values reg cc cl (R.few β.property)
      (fun l c (r : range (R.cut β)) γ ↦ IsExcluded R P c l r.val γ)
      (fun e h δ hd c' hc a₀ h₀ a₁ h₁ ↦ h δ hd c' hc a₀ (h₀.trans e) a₁ (h₁.trans e)) j
    obtain ⟨γ, hγ, above⟩ := R.bound reg few Subtype.val β
    refine ⟨k, hk, γ, hγ, fun c hc w ↦ ?_⟩
    obtain ⟨c', hc', l, hl, δ, h⟩ := bad c hc k (hk.trans hj) (R.cut β w)
    obtain ⟨z, hz, d, e, v, hv, hv'⟩ := g l hl c' ⟨_, w, rfl⟩ δ h
    exact ⟨v, hv'.trans hc', fun ε he c'' hc'' ↦
      e ε ((above ⟨z, hz⟩).trans he) c'' (hc''.trans hv)⟩
  -- We do this κ many times. We construct a descending sequence in J and intervals [β,γ), one
  -- above the other, such that all restrictions to β are excluded from γ on.
  let none : R.SmallSet := ⟨∅, by simpa using reg.pos⟩
  have _ : Nonempty (J × R.SmallSet × R.SmallSet) := ⟨(j₀, none, none)⟩
  obtain ⟨f, hf, hd⟩ := exists_recursive_sequence (I := Idx κ)
    (fun _ (y : J × R.SmallSet × R.SmallSet) ↦ y.1 ≤ j₀ ∧ y.2.1 ≤ y.2.2 ∧ ∀ c ≤ c₀, ∀ w, ∃ c' ≤ c,
      IsExcluded R P c' y.1 (R.cut y.2.1 w) y.2.2) (fun _ _ y z ↦ z.1 ≤ y.1 ∧ y.2.2 ≤ z.2.1) (by
    intro i f hf hd
    have few := (mk_predecessors_lt κ i).trans small
    obtain ⟨j, hj, l⟩ := exists_lower_bound_below cl j₀ few (fun k ↦ (f k).1)
      (antitone_iff_forall_lt.mpr fun k l e ↦ (hd k l e).1) fun k ↦ (hf k).1
    obtain ⟨β, _, hβ⟩ := R.bound reg few (fun k ↦ (f k).2.2) none
    obtain ⟨j', hj', γ, m, g⟩ := kill j hj β
    exact ⟨(j', β, γ), ⟨hj'.trans hj, m, g⟩, fun k ↦ ⟨hj'.trans (l k), hβ k⟩⟩)
  obtain ⟨j, hj, l⟩ := exists_lower_bound_below cl j₀ ((mk_ord_toType κ).trans_lt small)
    (fun i ↦ (f i).1) (antitone_iff_forall_lt.mpr fun k l e ↦ (hd k l e).1) fun k ↦ (hf k).1
  -- Below a lower bound j of this sequence there is still a disagreement, with the help of some w.
  -- But w misses one of the intervals [β,γ). So its restriction to β is also its restriction to γ,
  -- and it has been excluded from γ on, a contradiction.
  obtain ⟨c, hc, a, h₀, a', h₁, w, h⟩ := split c₀ le_rfl j hj
  obtain ⟨i, e⟩ := R.misses (mk_ord_toType κ).ge w (fun i j l ↦ (hd i j l).2) fun i ↦ (hf i).2.1
  obtain ⟨c', hc', no⟩ := (hf i).2.2 c hc w
  exact no _ le_rfl c' le_rfl a (h₀.trans (l i)) a' (h₁.trans (l i)) w e.symm (mono hc' h)

end

/-! ### One node of the tree

In the next section we construct a tree of labels. At every address we are given an element q, and
an element x which extends q truly at a condition c of C. We have to find two extensions p and p' of
q, in the uniform sense, which are decided. Moreover x, or some extension of it, has to extend both
of them. The condition c must not change too much during the construction. Here C is covered by the
product of a <χ-closed partial ordering H and a partial ordering L with the χ-chain condition, and
we shall extend only the condition of H. So p and p' have to be decided below all conditions with a
given coordinate e₁ in L.

There are two cases. If any two elements are equivalent in the true sense, and if W has no
coordinates, then the chain condition for L is sufficient. In the general case we first choose a
root r. We consider the conditions of L below e₁ for which there are decided extensions of q with
the help of a condition of W with the root r. There is a maximal antichain of such conditions. We
glue the elements which belong to its members: there is an extension p of q which lies uniformly
below the element for e whenever e belongs to the generic filter. For this purpose the coordinate in
L of a condition of C has to be known to U.
-/

section
variable {θ δ κ χ : Cardinal.{u}} {C U Y W K V H L : Type u} [Preorder C] [Preorder U] [Preorder W]
    [Preorder H] [Preorder L] {σ : Posets.Projection C U} {N : PosetName U Y} {X : PosetName C Y}
    (h : UniformComparison σ N X δ)
    {T : K → IncompatibleNodes (X.pull (.fst C W)).TwoStep θ V}
    {u₀ : (N.pull ((Projection.fst C W).comp σ)).TwoStep}
    (S : ∀ k, BranchPiece ((h.pull (.fst C W)).toTrue.pull (T k)) u₀) (words : Restrictions W θ κ)

/-- Below c, the elements a and a' with the common extension y can always be decided with the help
of a condition of W whose coordinates lie in `hi`, and whose restriction to some set between `lo`
and `hi` is r. -/
def DecidesFrom (r : W) (c : C) (a a' y : Y) (lo hi : words.SmallSet) (i : Idx θ) : Prop :=
  ∀ d ≤ c, ∃ e ≤ d, ∃ w, ∃ γ : words.SmallSet, lo ≤ γ ∧ γ ≤ hi ∧ words.cut hi w = w ∧
    words.cut γ w = r ∧ Decides (h.pull (.fst C W)) S (e, w) a a' y i

variable {h S words} in
/-- This remains true for extensions of c and y, and for a larger interval. -/
theorem DecidesFrom.mono {r : W} {c d : C} {a a' y z : Y} {lo hi lo' hi' : words.SmallSet}
    {i j : Idx θ} (g : DecidesFrom h S words r c a a' y lo hi i) (dc : d ≤ c) (hy : X.le d z y)
    (l : X.le d z a) (l' : X.le d z a') (hl : lo' ≤ lo) (hh : hi ≤ hi') (ij : i ≤ j) :
    DecidesFrom h S words r d a a' z lo' hi' j := by
  intro e he
  obtain ⟨f, hf, w, γ, h₁, h₂, h₃, h₄, dec⟩ := g e (he.trans dc)
  have fd := hf.trans he
  exact ⟨f, hf, w, γ, hl.trans h₁, h₂.trans hh, words.cut_eq_of_subset hh h₃, h₄,
    dec.mono le_rfl (N.refl _ _) (N.refl _ _) (X.mono fd hy) (X.mono fd l) (X.mono fd l') ij⟩

/-- The step at a node of the tree is possible below j and c₁, with the root r. Here π is the
projection from H × L to C. Let x extend q ≤ j truly at the image of (k₀,e₁). Then k₀ and x can be
extended to k and x', such that x' extends two extensions p and p' of q which can be decided below
the image of (k,e₁) with the help of conditions of W with the root r, above a given set `lo` of
coordinates. -/
def HasNodes (π : Posets.Projection (H × L) C) (j : N.TermForcing) (c₁ : C) (r : W) : Prop :=
  ∀ k₀ e₁, π (k₀, e₁) ≤ c₁ → ∀ q ≤ j, ∀ x : N.TermForcing, X.le (π (k₀, e₁)) x.val q.val →
    ∀ lo : words.SmallSet, ∃ k ≤ k₀, ∃ x' ≤ x, ∃ p ≤ q, ∃ p' ≤ q, X.le (π (k, e₁)) x'.val p.val ∧
      X.le (π (k, e₁)) x'.val p'.val ∧ ∃ hi i,
        DecidesFrom h S words r (π (k, e₁)) p.val p'.val x'.val lo hi i

variable {h S words}

/-- The first case: any two elements are equivalent in the true sense, and W is trivial. -/
theorem hasNodes_of_trivial (dec : CanDecide (h.pull (.fst C W)) S) (reg : θ.IsRegular)
    (tX : ∀ c a b, X.le c a b) (tW : ∀ v w : W, v ≤ w) (flat : ∀ S w, words.cut S w = w)
    (regχ : χ.IsRegular) (χδ : χ ≤ δ) (χθ : χ ≤ θ) (clH : IsLtClosed χ H)
    (ccL : ChainCondition χ L) (π : Posets.Projection (H × L) C) (j : N.TermForcing) (c₁ : C)
    (r : W) : HasNodes h S words π j c₁ r := by
  intro k₀ e₁ _ q _ x _ lo
  have cN : IsLtClosed χ N.TermForcing := closed_of_directed (h.closed.mono χδ).fixed
  have low {k k' : H} {e e' : L} (hk : k ≤ k') (he : e ≤ e') : π (k, e) ≤ π (k', e') :=
    π.mono ⟨hk, he⟩
  -- Fewer than χ conditions of L are enough to see that p and p' are decided.
  obtain ⟨⟨k, p, p'⟩, ⟨hk, hp, hp'⟩, A, small, g⟩ := exists_few_values regχ ccL
    (closed_prod clH (closed_prod cN cN)) (T := PUnit.{u+1})
    ((mk_lt_aleph0 _).trans_le regχ.aleph0_le) (fun y e _ i ↦
      Decides (h.pull (.fst C W)) S (π (y.1, e), r) y.2.1.val y.2.2.val x.val i)
    (fun l g ↦ g.mono ⟨low l.1 le_rfl, le_rfl⟩ (l.2.1 _) (l.2.2 _) (X.refl _ _) (tX _ _ _)
      (tX _ _ _) le_rfl) (k₀, q, q)
  obtain ⟨i₁, hi⟩ := exists_strict_bound reg (small.trans_le χθ) (Subtype.val : A → Idx θ)
  refine ⟨k, hk, x, le_rfl, p, hp, p', hp', tX _ _ _, tX _ _ _, lo, i₁, fun c hc ↦ ?_⟩
  obtain ⟨⟨k₁, e⟩, ⟨l₁, _⟩, l₃⟩ := π.lift _ _ hc
  obtain ⟨⟨d, w⟩, ⟨hd, _⟩, b, b', y, i, hb, hb', _, _, _, g'⟩ :=
    dec (c := (π (k₁, e), r)) (y := x.val) (tX _ _ p.val) (tX _ _ p'.val)
  obtain ⟨⟨k₂, e₂⟩, ⟨m₁, m₂⟩, m₃⟩ := π.lift (k₁, e) d hd
  obtain ⟨i', mem, e₃, g₃, v, v₃, v₂⟩ := g (k₂, ⟨b⟩, ⟨b'⟩) ⟨m₁.trans l₁, hb, hb'⟩ e₂ ⟨⟩ i
    (g'.mono ⟨m₃, tW _ _⟩ (N.refl _ _) (N.refl _ _) (tX _ _ _) (tX _ _ _) (tX _ _ _) le_rfl)
  exact ⟨π (k₁, v), (low le_rfl (v₂.trans m₂)).trans l₃, r, lo, le_rfl, le_rfl, flat _ _, flat _ _,
    g₃.mono ⟨low l₁ v₃, le_rfl⟩ (N.refl _ _) (N.refl _ _) (X.refl _ _) (tX _ _ _) (tX _ _ _)
      (hi ⟨i', mem⟩).le⟩

variable {π : Posets.Projection (H × L) C} {read : U → L}

include h in
/-- Suppose that the coordinate in L of a condition (k,e) can be read off from the image of (k,e) in
U. Let fewer than δ extensions a_i of q be attached to pairwise incompatible conditions e_i of L,
and let x extend each a_i truly at the image of (k,e_i). Then some p ≤ q extends a_i uniformly
whenever e_i belongs to the generic filter, and some extension of x extends p truly. -/
theorem glue (mono : Monotone read) (exact : ∀ y, read (σ (π y)) = y.2) {I : Type u}
    (small : #I < δ) (e : I → L) (apart : ∀ i j, i ≠ j → ¬∃ r, r ≤ e i ∧ r ≤ e j)
    (q x : N.TermForcing) (a : I → N.TermForcing) (aq : ∀ i, a i ≤ q) (k : H) (e₁ : L)
    (xq : X.le (π (k, e₁)) x.val q.val) (xa : ∀ i, X.le (π (k, e i)) x.val (a i).val) :
    ∃ p ≤ q, ∃ x' ≤ x, (∀ i u, read u ≤ e i → N.le u p.val (a i).val) ∧
      X.le (π (k, e₁)) x'.val p.val := by
  obtain ⟨p, hp, pa, l⟩ := h.belowAll small (f := fun i ↦ (a i).val)
    (A := fun i u ↦ read u ≤ e i) (fun _ _ _ l h ↦ (mono l).trans h) (fun u i j k k' ↦ by
      obtain rfl : i = j := by_contra fun n ↦ apart i j n ⟨_, k, k'⟩
      exact ⟨u, le_rfl, i, k, N.refl _ _, N.refl _ _⟩) (fun i u _ ↦ aq i u) xq
    fun i d hd low ↦ X.dense fun r hr ↦ by
      obtain ⟨⟨k', e'⟩, l, m⟩ := π.lift _ r (hr.trans hd)
      have e'i : e' ≤ e i := (exact (k', e')).ge.trans ((mono (σ.mono (m.trans hr))).trans low)
      exact ⟨_, m, X.mono (π.mono (show (k', e') ≤ (k, e i) from ⟨l.1, e'i⟩)) (xa i)⟩
  obtain ⟨x', hx, m⟩ := h.under l
  exact ⟨⟨p⟩, hp, ⟨x'⟩, hx, pa, m⟩

/-- The second case. We take a root, and we glue the elements which belong to the members of a
maximal antichain of L. -/
theorem exists_hasNodes (dec : CanDecide (h.pull (.fst C W)) S) (reg : θ.IsRegular)
    (gap : κ < θ) (cc : ChainCondition θ C) (cN : IsLtClosed θ N.TermForcing)
    (mono : Monotone read) (exact : ∀ y, read (σ (π y)) = y.2) (regχ : χ.IsRegular) (χδ : χ ≤ δ)
    (χθ : χ ≤ θ) (clH : IsLtClosed χ H) (ccL : ChainCondition χ L) (c₀ : C) (a₀ : N.TermForcing)
    (w₀ : W) : ∃ c ≤ c₀, ∃ j ≤ a₀, ∃ r ≤ w₀, HasNodes h S words π j c r := by
  have low {k k' : H} {e e' : L} (hk : k ≤ k') (he : e ≤ e') : π (k, e) ≤ π (k', e') :=
    π.mono ⟨hk, he⟩
  -- We say that a and a' disagree with the help of w if they have been decided at w, and we take a
  -- root r for this relation. It extends w₀.
  obtain ⟨c₁, h₁, j, hj, r, root⟩ := exists_root words (P := fun c (a a' : N.TermForcing) w ↦
      w ≤ w₀ ∧ ∃ y i, X.le c y a.val ∧ X.le c y a'.val ∧
        Decides (h.pull (.fst C W)) S (c, w) a.val a'.val y i) reg gap cc cN
    (fun l ⟨g, y, i, l₁, l₂, d⟩ ↦ ⟨g, y, i, X.mono l l₁, X.mono l l₂, d.mono ⟨l, le_rfl⟩
      (N.refl _ _) (N.refl _ _) (X.refl _ _) (X.mono l l₁) (X.mono l l₂) le_rfl⟩) c₀ a₀ (by
      intro c _ j _
      obtain ⟨⟨d, w⟩, ⟨hd, hw⟩, b, b', x, i, hb, hb', _, l, l', g⟩ :=
        dec (c := (c, w₀)) (X.refl c j.val) (X.refl c j.val)
      exact ⟨d, hd, ⟨b⟩, hb, ⟨b'⟩, hb', w, hw, x, i, l, l', g⟩)
  have root {c'} (hc : c' ≤ c₁) {j'} (hj : j' ≤ j) (β) := by
    have := root c' hc j' hj β
    unfold IsExcluded at this
    push Not at this
    exact this
  have rw₀ : r ≤ w₀ := by
    obtain ⟨γ, hγ, _, _, _, _, _, _, w, rfl, hw, _⟩ :=
      root le_rfl le_rfl ⟨words.supp w₀, (words.small w₀).trans gap⟩
    exact (words.mono hw γ).trans_eq (words.cut_eq_of_subset hγ (words.full w₀))
  refine ⟨c₁, h₁, j, hj, r, rw₀, fun k₀ e₁ k₀c q qj x xq lo ↦ ?_⟩
  -- We extend k₀ and x, such that there is a maximal antichain of conditions e_i ≤ e₁ of L for
  -- which a decided pair (a_i,a_i') of elements below q has been found.
  let R (y : H × N.TermForcing) (e : L) (_ : PUnit.{u+1})
      (a : N.TermForcing × N.TermForcing × W × words.SmallSet × Idx θ) : Prop :=
    (e ≤ e₁ ∧ a.1 ≤ q ∧ a.2.1 ≤ q ∧ X.le (π (y.1, e)) y.2.val a.1.val ∧
      X.le (π (y.1, e)) y.2.val a.2.1.val) ∧ lo ≤ a.2.2.2.1 ∧ words.cut a.2.2.2.1 a.2.2.1 = r ∧
      Decides (h.pull (.fst C W)) S (π (y.1, e), a.2.2.1) a.1.val a.2.1.val y.2.val a.2.2.2.2
  obtain ⟨⟨k, x₂⟩, ⟨hk, hx₂⟩, I, e, _, a, small, ev, apart, maxi⟩ := exists_maximal_antichain regχ
    ccL (closed_prod clH (cN.mono χθ)) ((mk_lt_aleph0 _).trans_le regχ.aleph0_le) R
    (fun l ⟨⟨g₁, g₂, g₃, g₄, g₅⟩, g₆, g₇, g₈⟩ ↦
      have m := low l.1 le_rfl
      have xx := h.byAll l.2 _
      have m₁ := X.trans xx (X.mono m g₄)
      have m₂ := X.trans xx (X.mono m g₅)
      ⟨⟨g₁, g₂, g₃, m₁, m₂⟩, g₆, g₇,
        g₈.mono ⟨m, le_rfl⟩ (N.refl _ _) (N.refl _ _) xx m₁ m₂ le_rfl⟩) (k₀, x)
  have apart (i i') (n : i ≠ i') := apart i i' n rfl
  have xq := X.trans (h.byAll hx₂ _) (X.mono (low hk le_rfl) xq)
  -- We glue the elements a_i, and also the elements a_i'.
  obtain ⟨p, hp, x₃, h₃, pa, px⟩ := glue (h := h) mono exact (small.trans_le χδ) e apart q x₂
    (fun i ↦ (a i).1) (fun i ↦ (ev i).1.2.1) k e₁ xq fun i ↦ (ev i).1.2.2.2.1
  obtain ⟨p', hp', x₄, h₄, pa', px'⟩ := glue (h := h) mono exact (small.trans_le χδ) e apart q x₃
    (fun i ↦ (a i).2.1) (fun i ↦ (ev i).1.2.2.1) k e₁ (X.trans (h.byAll h₃ _) xq)
    fun i ↦ X.trans (h.byAll h₃ _) (ev i).1.2.2.2.2
  obtain ⟨hi, _, h₇⟩ := words.bound reg (small.trans_le χθ) (fun i ↦ (⟨(a i).2.2.2.1.val ∪
    words.supp (a i).2.2.1, (mk_union_le _ _).trans_lt (add_lt_of_lt reg.aleph0_le
      (a i).2.2.2.1.property ((words.small _).trans gap))⟩ : words.SmallSet)) lo
  obtain ⟨i₁, hi₁⟩ := exists_strict_bound reg (small.trans_le χθ) fun i ↦ (a i).2.2.2.2
  refine ⟨k, hk, x₄, (h₄.trans h₃).trans hx₂, p, hp, p', hp', X.trans (h.byAll h₄ _) px, px', hi,
    i₁, fun c hc ↦ ?_⟩
  -- Below (k,e₁) every condition can be extended to one which has found a decision. So it is
  -- compatible with some e_i.
  obtain ⟨⟨k₁, e'⟩, ⟨l₁, l₂⟩, l₃⟩ := π.lift _ _ hc
  have m : π (k₁, e') ≤ π (k, e₁) := low l₁ l₂
  obtain ⟨q', hq, qx⟩ := h.under (X.mono m xq)
  obtain ⟨γ, hγ, c', hc', b, hb, b', hb', w, hw, _, y, i, l, l', g⟩ :=
    root (m.trans ((low hk le_rfl).trans k₀c)) (j' := ⟨q'⟩) (fun u ↦ N.trans (hq u) (qj u)) lo
  obtain ⟨⟨k₂, e₂⟩, ⟨m₁, m₂⟩, m₃⟩ := π.lift (k₁, e') c' hc'
  obtain ⟨x', hx', xy⟩ := h.under (X.trans l (X.trans (h.byAll hb c') (X.mono hc' qx)))
  have xy := X.mono m₃ xy
  have t := X.trans xy (X.mono m₃ l)
  have t' := X.trans xy (X.mono m₃ l')
  obtain ⟨i, _, v, v₁, v₂⟩ := maxi (k₂, ⟨x'⟩) ⟨m₁.trans l₁, hx'⟩ e₂ ⟨⟩ (b, b', w, γ, i)
    ⟨⟨m₂.trans l₂, fun u ↦ N.trans (hb u) (hq u), fun u ↦ N.trans (hb' u) (hq u), t, t'⟩, hγ, hw,
      g.mono ⟨m₃, le_rfl⟩ (N.refl _ _) (N.refl _ _) xy t t' le_rfl⟩
  obtain ⟨_, g₆, g₇, g₈⟩ := ev i
  have m₄ : π (k₁, v) ≤ c := (low le_rfl (v₂.trans m₂)).trans l₃
  have at_i : read (σ (π (k₁, v))) ≤ e i := (exact _).trans_le v₁
  exact ⟨_, m₄, (a i).2.2.1, _, g₆, subset_union_left.trans (h₇ i),
    words.cut_eq_of_subset (subset_union_right.trans (h₇ i)) (words.full _), g₇,
    g₈.mono ⟨low l₁ v₁, le_rfl⟩ (pa i _ at_i) (pa' i _ at_i) (h.byAll (h₄.trans h₃) _)
      (X.mono (m₄.trans hc) (X.trans (h.byAll h₄ _) px)) (X.mono (m₄.trans hc) px') (hi₁ i).le⟩

end

/-! ### The tree of labels

The places of our tree are the elements of a well-ordering I of type κ, and its nodes are the
addresses of MitchellForcing/BinarySequences: a place a with a sequence of names for the bits before
a. At every address s we choose two labels `lab s 0` and `lab s 1`. If the address t passes through
s and has the bit d there, then both labels at t extend `lab s d` uniformly. Moreover all labels are
extended by one element x in the true sense. For every place a we choose an interval between two
small sets `lo a` and `hi a` of coordinates of W, such that these intervals lie one above the other.
The labels at an address with the place a are decided with the help of conditions of W whose
coordinates lie in `hi a`, and whose restriction to some set above `lo a` is the root r.

The construction is by recursion along a well-ordering of all addresses in which smaller places come
first. At the address s we take a uniform lower bound of all labels which s requests, that is, of
the labels at the addresses through which s passes, and we extend it as in the preceding section.
There are only few addresses, and so the conditions of H which are chosen in the course of the
construction have a lower bound.
-/

section
variable {δ χ : Cardinal.{u}} {C U Y I A : Type u} [Preorder C] [Preorder U] [LinearOrder I]
    {σ : Posets.Projection C U} {N : PosetName U Y} {X : PosetName C Y}
    {val : A → ElementName U Bit.{u}}

/-- Let labels `lab s d` be attached to some of the addresses, such that the labels at an address t
extend those of the earlier addresses through which t passes. If x extends all labels truly at c,
then the labels along a given path have a uniform lower bound which extends x at c. -/
theorem UniformComparison.along (h : UniformComparison σ N X δ) (inf : ℵ₀ ≤ χ) (le : χ ≤ δ)
    {T : Type u} (count : #T < χ) {ad : T → Address I A} (inj : ad.Injective)
    (ℓ : Listing (I := I) val) (j : Y) (lab : T → Bit.{u} → Y)
    (below : ∀ s d, N.ForcedByAll (lab s d) j)
    (prev : ∀ {s t d u}, (Listing.ofAddress (ad t) : Listing val).Passes (ad s) d u → ∀ e,
      N.le u (lab t e) (lab s d)) {c : C} {x : Y} (xj : X.le c x j)
    (xl : ∀ s d, X.le c x (lab s d)) : ∃ y, N.ForcedByAll y j ∧
      (∀ s d u, ℓ.Passes (ad s) d u → N.le u y (lab s d)) ∧ X.le c y x := by
  have cmp {s t d e u} (h : ℓ.Passes (ad s) d u) (k : ℓ.Passes (ad t) e u)
      (l : (ad s).1 < (ad t).1) : ∃ v ≤ u, N.le v (lab t e) (lab s d) :=
    let ⟨v, vu, p⟩ := h.through k l
    ⟨v, vu, prev p e⟩
  obtain ⟨y, hy, hl, l⟩ := h.belowAll (I := T × Bit.{u})
    ((prod_small inf count ((mk_lt_aleph0 _).trans_le inf)).trans_le le) (f := fun t ↦ lab t.1 t.2)
    (A := fun t ↦ ℓ.Passes (ad t.1) t.2) (fun _ _ _ l a ↦ Listing.Passes.mono a l) (by
      rintro u ⟨s, d⟩ ⟨t, e⟩ h k
      rcases lt_trichotomy (ad s).1 (ad t).1 with l | l | l
      · obtain ⟨v, vu, c⟩ := cmp h k l
        exact ⟨v, vu, (t, e), Listing.Passes.mono k vu, c, N.refl _ _⟩
      · obtain ⟨st, rfl⟩ := Listing.Passes.unique h k l
        obtain rfl := inj st
        exact ⟨u, le_rfl, _, h, N.refl _ _, N.refl _ _⟩
      obtain ⟨v, vu, c⟩ := cmp k h l
      exact ⟨v, vu, (s, d), Listing.Passes.mono h vu, N.refl _ _, c⟩)
    (fun _ u _ ↦ below _ _ u) xj fun t _ hd _ ↦ X.mono hd (xl t.1 t.2)
  exact ⟨y, hy, fun s d ↦ hl (s, d), l⟩

end

section
variable {θ δ χ κ : Cardinal.{u}} {C U Y W K V H L A : Type u} [Preorder C] [Preorder U]
    [Preorder W] [Preorder H] [Preorder L] {σ : Posets.Projection C U} {N : PosetName U Y}
    {X : PosetName C Y} (h : UniformComparison σ N X δ)
    {T : K → IncompatibleNodes (X.pull (.fst C W)).TwoStep θ V}
    {u₀ : (N.pull ((Projection.fst C W).comp σ)).TwoStep}
    (S : ∀ k, BranchPiece ((h.pull (.fst C W)).toTrue.pull (T k)) u₀) (words : Restrictions W θ κ)
    (val : A → ElementName U Bit.{u})

/-- A tree of labels below j, over the condition c of C, with the root r. The element x extends all
labels, and α is a bound for the levels which have been used. -/
structure LabelTree (j : N.TermForcing) (c : C) (r : W) (x : N.TermForcing) (α : Idx θ) where
  lab : Address (Idx κ) A → Bit.{u} → N.TermForcing
  lo : Idx κ → words.SmallSet
  hi : Idx κ → words.SmallSet
  fit : ∀ a, lo a ≤ hi a
  next : ∀ {a b}, a < b → hi a ≤ lo b
  below : ∀ s d, lab s d ≤ j
  above : ∀ s d, X.le c x.val (lab s d).val
  prev : ∀ {s t d u}, (Listing.ofAddress t : Listing val).Passes s d u → ∀ e,
    N.le u (lab t e).val (lab s d).val
  decided : ∀ s, DecidesFrom h S words r c (lab s ⟨false⟩).val (lab s ⟨true⟩).val x.val (lo s.1)
    (hi s.1) α

variable {h S words}

/-- If the step at a node is always possible, then there is a tree of labels. -/
theorem exists_labelTree {π : Posets.Projection (H × L) C} {j : N.TermForcing} {c₁ : C} {r : W}
    (nodes : HasNodes h S words π j c₁ r) (reg : θ.IsRegular) (inf : ℵ₀ ≤ χ)
    (count : #(Address (Idx κ) A) < χ) (χδ : χ ≤ δ) (χθ : χ ≤ θ) (clH : IsLtClosed χ H) (k₁ : H)
    (e₁ : L) (hk₁ : π (k₁, e₁) ≤ c₁) (α₀ : Idx θ) : ∃ k ≤ k₁, ∃ x ≤ j, ∃ α ≥ α₀,
      Nonempty (LabelTree h S words val j (π (k, e₁)) r x α) := by
  obtain ⟨_, wf, up⟩ := ordered (Idx κ) A
  have cl : IsLtClosed χ (H × N.TermForcing) :=
    closed_prod clH (closed_of_directed (h.closed.mono χδ).fixed)
  have mono {k k' : H} (l : k ≤ k') : π (k, e₁) ≤ π (k', e₁) := π.mono ⟨l, le_rfl⟩
  let Z := (H × N.TermForcing) × (Bit.{u} → N.TermForcing) × words.SmallSet × words.SmallSet × Idx θ
  let zero : words.SmallSet := ⟨∅, by simpa using reg.pos⟩
  have _ : Nonempty Z := ⟨((k₁, j), fun _ ↦ j, zero, zero, α₀)⟩
  have low {v s d u} (g : (Listing.ofAddress v : Listing val).Passes s d u) : s < v :=
    let ⟨_, ⟨l, _⟩, _⟩ := g; up _ _ l
  obtain ⟨g, hg, R⟩ := exists_recursive_sequence (I := Address (Idx κ) A) (fun _ (y : Z) ↦
      y.1 ≤ (k₁, j) ∧ (∀ d, y.2.1 d ≤ j) ∧ (∀ d, X.le (π (y.1.1, e₁)) y.1.2.val (y.2.1 d).val) ∧
        DecidesFrom h S words r (π (y.1.1, e₁)) (y.2.1 ⟨false⟩).val (y.2.1 ⟨true⟩).val y.1.2.val
          y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    (fun s t y z ↦ z.1 ≤ y.1 ∧ y.2.2.2.1 ≤ z.2.2.1 ∧ ∀ d u, (Listing.ofAddress t :
      Listing val).Passes s d u → ∀ e, N.le u (z.2.1 e).val (y.2.1 d).val) (by
    intro v f hf hd
    have small : #(Iio v) < χ := (mk_set_le _).trans_lt count
    obtain ⟨⟨k₀, x₀⟩, le₀, lb⟩ := exists_lower_bound_below cl (k₁, j) small (fun m ↦ (f m).1)
      (antitone_iff_forall_lt.mpr fun m n l ↦ (hd m n l).1) fun m ↦ (hf m).1
    obtain ⟨β, _, hβ⟩ := words.bound reg (small.trans_le χθ) (fun m ↦ (f m).2.2.2.1) zero
    -- We take a uniform lower bound q of all labels along the address v.
    obtain ⟨q, hq, ql, l⟩ := h.along inf χδ small Subtype.val_injective (Listing.ofAddress v) j.val
      (fun s d ↦ ((f s).2.1 d).val) (fun s ↦ (hf s).2.1) (fun k ↦ (hd _ _ (low k)).2.2 _ _ k)
      (c := π (k₀, e₁)) (h.byAll le₀.2 _) fun s d ↦
        X.trans (h.byAll (lb s).2 _) (X.mono (mono (lb s).1) ((hf s).2.2.1 d))
    obtain ⟨x₁, hx, m⟩ := h.under l
    obtain ⟨k, hk, x, hx', p, hp, p', hp', xp, xp', β', i, dec⟩ :=
      nodes k₀ e₁ ((mono le₀.1).trans hk₁) ⟨q⟩ hq ⟨x₁⟩ m β
    have xx : (k, x) ≤ (k₀, x₀) := ⟨hk, hx'.trans hx⟩
    refine ⟨((k, x), fun b ↦ bif b.down then p' else p, β, β', i), ⟨xx.trans le₀, ?_, ?_, dec⟩,
      fun m ↦ ⟨xx.trans (lb m), hβ m, ?_⟩⟩
    · rintro ⟨_|_⟩ u
      exacts [N.trans (hp u) (hq u), N.trans (hp' u) (hq u)]
    · rintro ⟨_|_⟩
      exacts [xp, xp']
    rintro d u k ⟨_|_⟩
    exacts [N.trans (hp u) (ql m d u k), N.trans (hp' u) (ql m d u k)])
  obtain ⟨⟨k, x⟩, le₁, lb⟩ := exists_lower_bound_below cl (k₁, j) count (fun m ↦ (g m).1)
    (antitone_iff_forall_lt.mpr fun m n l ↦ (R m n l).1) fun m ↦ (hg m).1
  have few (p : Address (Idx κ) A → Prop) : #{m // p m} < θ :=
    (mk_subtype_le _).trans_lt (count.trans_le χθ)
  obtain ⟨α, hα⟩ := exists_strict_bound reg (option_small reg.aleph0_le (count.trans_le χθ))
    fun m ↦ m.elim α₀ fun m ↦ (g m).2.2.2.2
  choose lo hlo using fun a ↦ words.exists_lub reg (few (·.1 < a)) fun m ↦ (g m).2.2.2.1
  choose hi hhi using fun a ↦ words.exists_lub reg (few (·.1 ≤ a)) fun m ↦ (g m).2.2.2.1
  have abv (s d) : X.le (π (k, e₁)) x.val ((g s).2.1 d).val :=
    X.trans (h.byAll (lb s).2 _) (X.mono (mono (lb s).1) ((hg s).2.2.1 d))
  exact ⟨k, le₁.1, x, le₁.2, α, (hα none).le, ⟨{
    lab s := (g s).2.1
    lo := lo
    hi := hi
    fit a := (hlo a).2 _ fun m ↦ (hhi a).1 ⟨m, m.2.le⟩
    next {a b} l := (hhi a).2 _ fun m ↦ (hlo b).1 ⟨m, m.2.trans_lt l⟩
    below s := (hg s).2.1
    above := abv
    prev k := (R _ _ (low k)).2.2 _ _ k
    decided s := (hg s).2.2.2.mono (mono (lb s).1) (h.byAll (lb s).2 _) (abv s _) (abv s _)
      ((hlo s.1).2 _ fun m ↦ (R m s (up _ _ m.2)).2.1) ((hhi s.1).1 ⟨s, le_rfl⟩)
      (hα (some s)).le }⟩⟩

end

/-! ### The branch lemma

Let a tree of labels be given, and fix a level l above its bound α. For each of the θ many binary
sequences we take a uniform lower bound of the labels along the sequence, and extend it to an
element which decides a node on the level l, for one of the relations. This needs a condition of C
and a condition of W. The condition of W has fewer than κ coordinates, and so it misses the
intervals which belong to the places from some place on. We extend the condition of C such that it
decides the initial part of the sequence up to this place. All this is collected in a `Reading`.

By the pigeonhole principle and a chain condition there are two sequences whose data agree and are
compatible. They have the same initial part, and so they part at a late place. At this place the
interval is missed, and hence the pair of labels can be decided there. We have seen in the
introduction why it has to be joined for the common relation.
-/

section
variable {θ δ χ κ : Cardinal.{u}} {C U Y W K V H L A H₀ L₀ : Type u} [Preorder C] [Preorder U]
    [Preorder W] [Preorder H] [Preorder L] [Preorder H₀] [Preorder L₀]
    {σ : Posets.Projection C U} {N : PosetName U Y} {X : PosetName C Y}
    {h : UniformComparison σ N X δ} {T : K → IncompatibleNodes (X.pull (.fst C W)).TwoStep θ V}
    {u₀ : (N.pull ((Projection.fst C W).comp σ)).TwoStep} {words : Restrictions W θ κ}
    {val : A → ElementName U Bit.{u}} (strings : BinarySequences val (Idx κ) θ) {n : Idx θ}
    (P : CoveringPieces (fun k ↦ (h.pull (.fst C W)).toTrue.pull (T k)) u₀ n)

/-- The data for one of the binary sequences. The condition of C is given by an element of H₀ and an
element of L₀, where H₀ is closed and L₀ has a chain condition; `high` contains also an element of Y
which extends `label`. Moreover there are a condition of W, a relation with a node, and an initial
part of the sequence. -/
structure Reading (X : PosetName C Y) (W K V H₀ L₀ I A : Type u) [LinearOrder I] where
  high : H₀ × X.TermForcing
  small : L₀
  label : Y
  word : W
  rel : K
  node : V
  place : Address I A

variable (π₀ : Posets.Projection (H₀ × L₀) C)

/-- The condition of C which belongs to these data, where π₀ is the projection from H₀ × L₀. -/
abbrev Reading.base (t : Reading X W K V H₀ L₀ (Idx κ) A) : C := π₀ (t.high.1, t.small)

variable {j x : N.TermForcing} {c₁ : C} {r : W} {α : Idx θ}
    (D : LabelTree h P.part words val j c₁ r x α)

/-- The data t belong to the i-th sequence, below c, w and z₀: the element `label` extends all
labels along the sequence uniformly, and it puts `node`, on the level l, into the piece for the
relation `rel`. From `place` on the condition `word` misses all intervals, and up to `place` the
sequence has been decided. -/
structure IsReading (c : C) (w : W) (z₀ : H₀ × X.TermForcing) (l i : Idx θ)
    (t : Reading X W K V H₀ L₀ (Idx κ) A) : Prop where
  base_le : t.base π₀ ≤ c
  word_le : t.word ≤ w
  high_le : t.high ≤ z₀
  ext : X.le (t.base π₀) t.high.2.val t.label
  along : ∀ s d u, (strings.listing i).Passes s d u → N.le u t.label (D.lab s d).val
  reads : (P.part t.rel).read ((t.base π₀, t.word), t.label) (l, t.node)
  free : ∀ a ≥ t.place.1, words.cut (D.lo a) t.word = words.cut (D.hi a) t.word
  path : ∃ f, (strings.listing i).read t.place.1 f (σ (t.base π₀)) ∧
    ∀ s (hs : s < t.place.1), f s = t.place.2 ⟨s, hs⟩

/-- There are such data for the i-th sequence, where `high` lies below a given z ≤ z₀. -/
theorem exists_reading (reg : κ.IsRegular) (inf : ℵ₀ ≤ χ) (count : #(Address (Idx κ) A) < χ)
    (χδ : χ ≤ δ) (cu : c₁ ≤ u₀.1.1) (ju : N.ForcedByAll j.val u₀.2) (xj : x ≤ j) (ru : r ≤ u₀.1.2)
    {z₀ : H₀ × X.TermForcing} {m₀ : L₀} {c : C} (z₀c : π₀ (z₀.1, m₀) ≤ c) (cc : c ≤ c₁)
    (z₀x : X.ForcedByAll z₀.2.val x.val) {w : W} (wr : w ≤ r) {l : Idx θ} (nl : n < l) (i : Idx θ)
    (z : H₀ × X.TermForcing) (hz : z ≤ z₀) :
    ∃ t, IsReading strings P π₀ D c w z₀ l i t ∧ t.high ≤ z := by
  have m₁ : π₀ (z.1, m₀) ≤ c :=
    (π₀.mono (show (z.1, m₀) ≤ (z₀.1, m₀) from ⟨hz.1, le_rfl⟩)).trans z₀c
  have zx (d) : X.le d z.2.val x.val := X.trans (hz.2 d) (z₀x d)
  -- We take a uniform lower bound of all labels along the i-th sequence, and extend it to an
  -- element which decides a node on the level l.
  obtain ⟨p, pj, pl, pz⟩ := h.along inf χδ count Function.injective_id (strings.listing i) j.val
    (fun s d ↦ (D.lab s d).val) D.below D.prev (c := π₀ (z.1, m₀)) (X.trans (zx _) (h.byAll xj _))
    fun s d ↦ X.trans (zx _) (X.mono (m₁.trans cc) (D.above s d))
  obtain ⟨⟨⟨c₂, w₁⟩, p₁⟩, ⟨⟨h₁, h₃⟩, h₂⟩, k, v, read⟩ := P.dense ((π₀ (z.1, m₀), w), p)
    ⟨⟨m₁.trans (cc.trans cu), wr.trans ru⟩, N.trans (pj _) (ju _)⟩ l nl
  obtain ⟨a, a₁, a₂⟩ := h.closed.refines h.inf _ _ _ h₂
  obtain ⟨y, hy, ya⟩ := h.under (X.trans (h.byAll a₂ c₂) (X.mono h₁ pz))
  -- There is a place from which on w₁ misses all intervals.
  let B : Set (Idx κ) := {a | words.cut (D.lo a) w₁ ≠ words.cut (D.hi a) w₁}
  obtain ⟨b, hb⟩ := exists_strict_bound (I := B) reg (by
    by_contra! g
    obtain ⟨a, e⟩ := words.misses g w₁ (β := fun a ↦ (D.lo a.val).val)
      (γ := fun a ↦ (D.hi a.val).val) (fun a b l ↦ D.next l) fun a ↦ D.fit a.val
    exact a.property e) Subtype.val
  obtain ⟨u₁, hu₁, f, hf⟩ := strings.dense i b (σ c₂)
  obtain ⟨c₃, hc₃, uc⟩ := σ.lift c₂ u₁ hu₁
  obtain ⟨⟨h', m'⟩, ⟨g₁, _⟩, g₃⟩ := π₀.lift (z.1, m₀) c₃ (hc₃.trans h₁)
  have g₄ := g₃.trans hc₃
  have zz : ((h', ⟨y⟩) : H₀ × X.TermForcing) ≤ z := ⟨g₁, fun d ↦ h.byAll hy d⟩
  exact ⟨⟨(h', ⟨y⟩), m', a, w₁, k, v, ⟨b, fun s ↦ f s⟩⟩, {
    base_le := g₄.trans (h₁.trans m₁)
    word_le := h₃
    high_le := zz.trans hz
    ext := X.mono g₄ ya
    along := fun s d u k ↦ N.trans (a₂ u) (pl s d u k)
    reads := (P.part k).mono (p := ((c₂, w₁), p₁)) ⟨⟨g₄, le_rfl⟩, N.mono (σ.mono g₄) a₁⟩ read
    free := fun a ha ↦ by_contra fun g ↦ (hb ⟨a, g⟩).not_ge ha
    path := ⟨f, (strings.listing i).mono ((σ.mono g₃).trans uc) hf, fun _ _ ↦ rfl⟩ }, zz⟩

include strings in
/-- The branch lemma. In the extension by the uniform comparison let a cover be given, that is,
pieces of branches for fewer than θ relations T k which together meet all high levels, where the
levels have fewer than θ nodes. Suppose that a tree of labels can be constructed, that U adds θ many
binary sequences of length κ, that the term forcing for the true comparison is <θ-closed, and that
the product of C and W is covered by the product of a <θ-closed partial ordering and one with the
θ-chain condition. Then there is a cover in the extension by the true comparison. It consists of one
piece for each address and each relation. -/
theorem exists_covers {π : Posets.Projection (H × L) C} {j : N.TermForcing}
    (nodes : HasNodes h P.part words π j c₁ r) (regκ : κ.IsRegular) (κχ : κ < χ)
    (count : #(Address (Idx κ) A) < χ) (χδ : χ ≤ δ) (χθ : χ ≤ θ) (clH : IsLtClosed χ H)
    (cX : IsLtClosed θ X.TermForcing) (fac : FactorsUpToProjection θ C W) (fewK : #K < θ)
    (fewV : #V < θ) (cu : c₁ ≤ u₀.1.1) (ju : N.ForcedByAll j.val u₀.2) (ru : r ≤ u₀.1.2)
    {k₁ : H} {e₁ : L} (hk₁ : π (k₁, e₁) ≤ c₁) : ∃ p ≤ (h.pull (.fst C W)).toTrue u₀, ∃ m,
      Nonempty (CoveringPieces (fun s : Address (Idx κ) A × K ↦ T s.2) p m) := by
  have reg := fac.reg
  have inf := reg.aleph0_le
  have infχ := regκ.aleph0_le.trans κχ.le
  obtain ⟨k, hk, x, xj, α, hα, ⟨D⟩⟩ :=
    exists_labelTree val nodes reg infχ count χδ χθ clH k₁ e₁ hk₁ n
  have cc₁ : π (k, e₁) ≤ c₁ := (π.mono (show (k, e₁) ≤ (k₁, e₁) from ⟨hk, le_rfl⟩)).trans hk₁
  refine ⟨((π (k, e₁), r), x.val), ⟨⟨cc₁.trans cu, ru⟩, h.byAll (fun u ↦ N.trans (xj u) (ju u)) _⟩,
    α, ⟨⟨fun s ↦ joinedPiece (h.pull (.fst C W)) P.part s.2 (D.lab s.1 ⟨false⟩).val
      (D.lab s.1 ⟨true⟩).val _, ?_⟩⟩⟩
  rintro ⟨⟨c, w⟩, y⟩ ⟨⟨ck, wr⟩, yx⟩ l lα
  obtain ⟨y₀, hy₀, y₀y⟩ := h.under yx
  obtain ⟨H₀, L₀, _, _, clH₀, cc, π₀, ⟨h₀, m₀⟩, hm₀⟩ := fac.cover c
  -- For every i we choose data for the i-th sequence, such that the conditions of the closed part
  -- form a descending sequence.
  have one := exists_reading strings P π₀ D regκ infχ count χδ (cc₁.trans cu) ju xj ru
    (z₀ := (h₀, ⟨y₀⟩)) hm₀ ck (fun d ↦ h.byAll hy₀ d) wr (hα.trans_lt lα)
  have _ : Nonempty (Reading X W K V H₀ L₀ (Idx κ) A) := ⟨(one n _ le_rfl).choose⟩
  obtain ⟨t, ht, desc⟩ := exists_recursive_sequence (I := Idx θ)
    (fun i t ↦ IsReading strings P π₀ D c w (h₀, ⟨y₀⟩) l i t) (fun _ _ t t' ↦ t'.high ≤ t.high) (by
      intro i f hf hd
      obtain ⟨z, hz, lz⟩ := exists_lower_bound_below (closed_prod clH₀ cX) (h₀, ⟨y₀⟩)
        (mk_predecessors_lt θ i) (fun m ↦ (f m).high) (antitone_iff_forall_lt.mpr hd)
        fun m ↦ (hf m).high_le
      obtain ⟨t, ht, h'⟩ := one i z hz
      exact ⟨t, ht, fun m ↦ h'.trans (lz m)⟩)
  -- By the pigeonhole principle there are θ many i with the same relation, the same node, the same
  -- place, and the same restriction to the union B of all intervals. Two of them are compatible.
  obtain ⟨B, _, hB⟩ := words.bound reg ((mk_ord_toType κ).trans_lt (κχ.trans_le χθ)) D.hi
    ⟨∅, by simpa using reg.pos⟩
  let col (i : Idx θ) : K × V × Address (Idx κ) A × range (words.cut B) :=
    ((t i).rel, (t i).node, (t i).place, ⟨words.cut B (t i).word, _, rfl⟩)
  obtain ⟨t₀, big⟩ := infinite_pigeonhole_card col θ (mk_ord_toType θ).ge inf (by
    rw [reg.cof_ord]
    exact prod_small inf fewK (prod_small inf fewV (prod_small inf (count.trans_le χθ)
      (words.few B.property))))
  obtain ⟨⟨i, ci⟩, ⟨i', ci'⟩, ne, ⟨m, e⟩, ⟨a₁, a₂⟩, a₃, a₄⟩ : ∃ i i' : {i // col i = t₀}, i ≠ i' ∧
      ∃ q : L₀ × W, q ≤ ((t i).small, (t i).word) ∧ q ≤ ((t i').small, (t i').word) := by
    by_contra! no
    exact (cc _ (fun i : {i // col i = t₀} ↦ ((t i.val).small, (t i.val).word))
      fun i i' ne ⟨q, a, b⟩ ↦ no i i' ne q a b).not_ge big
  have common {i} (ci : col i = t₀) : (t i).rel = t₀.1 ∧ (t i).node = t₀.2.1 ∧
      (t i).place = t₀.2.2.1 ∧ words.cut B (t i).word = t₀.2.2.2.val := by
    subst ci; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨w₁, hw, hw', cw⟩ := words.unite a₂ a₄
  obtain ⟨z, zi, zi'⟩ : ∃ z, z ≤ (t i).high ∧ z ≤ (t i').high := by
    rcases lt_trichotomy i i' with l | l | l
    exacts [⟨_, desc _ _ l, le_rfl⟩, ⟨_, le_rfl, l ▸ le_rfl⟩, ⟨_, le_rfl, desc _ _ l⟩]
  have di : π₀ (z.1, m) ≤ (t i).base π₀ := π₀.mono ⟨zi.1, a₁⟩
  have di' : π₀ (z.1, m) ≤ (t i').base π₀ := π₀.mono ⟨zi'.1, a₃⟩
  -- The two sequences part at some place a, where they pass through the same address (a,s).
  obtain ⟨u₁, hu₁, a, f, g, rf, rg, eq, b, b', bb, hb, hb'⟩ :=
    strings.split i i' (fun e ↦ ne (Subtype.ext e)) (σ (π₀ (z.1, m)))
  obtain ⟨u₂, hu₂, s, lead⟩ := Leads.dense (val := val) u₁ fun q : Iio a ↦ f q
  obtain ⟨d, hd, ud⟩ := σ.lift _ u₂ (hu₂.trans hu₁)
  have ud₁ := ud.trans hu₂
  have pi : (strings.listing i).Passes ⟨a, s⟩ b (σ d) :=
    ⟨f, (strings.listing i).mono ud₁ rf, lead.mono ud, (val _).mono ud₁ hb⟩
  have pi' : (strings.listing i').Passes ⟨a, s⟩ b' (σ d) :=
    ⟨g, (strings.listing i').mono ud₁ rg,
      (lead.mono ud).congr fun q ↦ (eq q.val q.property).mono ud₁, (val _).mono ud₁ hb'⟩
  -- This place does not come before the common place of the data for i and i'.
  have late : t₀.2.2.1.1 ≤ a := by
    by_contra! la
    have same {i : Idx θ} (ci : col i = t₀) (di : π₀ (z.1, m) ≤ (t i).base π₀) {f}
        (rf : (strings.listing i).read a f u₁) :
        BitsAgree val (σ d) (f a) (t₀.2.2.1.2 ⟨a, la⟩) := by
      have path := (ht i).path
      rw [(common ci).2.2.1] at path
      obtain ⟨f', rf', e⟩ := path
      have := (strings.listing i).agree la.le ((strings.listing i).mono ud₁ rf)
        ((strings.listing i).mono (σ.mono (hd.trans di)) rf') a le_rfl
      rwa [e a la] at this
    exact bb (((same ci di rf).trans (same ci' di' rg).symm) (σ d) le_rfl b b'
      ((val _).mono ud₁ hb) ((val _).mono ud₁ hb'))
  -- So the common extension w₁ of the two conditions of W misses the interval which belongs to a.
  have flat : words.cut (D.lo a) w₁ = words.cut (D.hi a) w₁ := by
    have same (S : Set words.I) (hS : S ⊆ B) : words.cut S w₁ = words.cut S (t i).word := by
      rw [← (words.cut_of_subset hS w₁).1, cw _ ((common ci).2.2.2.trans (common ci').2.2.2.symm),
        (words.cut_of_subset hS _).1]
    rw [same _ ((D.fit a).trans (hB a)), same _ (hB a),
      (ht i).free a ((common ci).2.2.1 ▸ late)]
  -- We decide the pair which belongs to the address (a,s) for the common relation, at a condition
  -- which extends d and w₁.
  have dc := hd.trans (di.trans (ht i).base_le)
  obtain ⟨e, he, w', γ, g₁, g₂, g₃, g₄, dec⟩ := D.decided ⟨a, s⟩ d (dc.trans ck)
  obtain ⟨w₂, n₁, n₂⟩ := words.merge (words.between g₁ g₂ flat) g₃
    ((hw.trans ((ht i).word_le.trans wr)).trans_eq g₄.symm)
  obtain ⟨⟨e₂, w₃⟩, ⟨h₂, h₃⟩, sf, st, dich⟩ := dec (e, w₂) ⟨le_rfl, n₂⟩ t₀.1
  have ed : e₂ ≤ d := h₂.trans he
  have ec := ed.trans dc
  have w₃w := h₃.trans (n₁.trans (hw.trans (ht i).word_le))
  have zy₀ : X.le e₂ z.2.val y₀ := X.trans (zi.2 _) ((ht i).high_le.2 _)
  -- For each of the two bits there is an element which extends the label for this bit, and which
  -- decides the common node.
  have side {i} (ci : col i = t₀) (hw : w₁ ≤ (t i).word) (di : π₀ (z.1, m) ≤ (t i).base π₀)
      (zi : z ≤ (t i).high) {b} (pi : (strings.listing i).Passes ⟨a, s⟩ b (σ d)) :
      ∃ y, N.le (σ e₂) y (D.lab ⟨a, s⟩ b).val ∧ X.le e₂ z.2.val y ∧
        (P.part t₀.1).read ((e₂, w₃), y) (l, t₀.2.1) := by
    have ei := ed.trans (hd.trans di)
    refine ⟨_, (ht i).along _ _ _ (pi.mono (σ.mono ed)), X.trans (zi.2 _) (X.mono ei (ht i).ext),
      (P.part _).mono (p := (((t i).base π₀, (t i).word), (t i).label))
        ⟨⟨ei, h₃.trans (n₁.trans hw)⟩, N.refl _ _⟩ ?_⟩
    have r := (ht i).reads
    rwa [(common ci).1, (common ci).2.1] at r
  have both (x : Bit.{u}) : ∃ y, N.le (σ e₂) y (D.lab ⟨a, s⟩ x).val ∧ X.le e₂ z.2.val y ∧
      (P.part t₀.1).read ((e₂, w₃), y) (l, t₀.2.1) := by
    have one := side ci hw di zi pi
    have two := side ci' hw' di' zi' pi'
    rcases x with ⟨_|_⟩ <;> rcases b with ⟨_|_⟩ <;> rcases b' with ⟨_|_⟩ <;>
      first | exact one | exact two | exact (bb rfl).elim
  obtain ⟨y₁, al, zt, rd⟩ := both ⟨false⟩
  obtain ⟨y₂, al', zt', rd'⟩ := both ⟨true⟩
  have zx := X.trans zy₀ (h.byAll hy₀ _)
  refine ⟨((e₂, w₃), z.2.val), ⟨⟨ec, w₃w⟩, X.trans zy₀ (X.mono ec y₀y)⟩, (⟨a, s⟩, t₀.1), t₀.2.1, ?_⟩
  rcases dich with ⟨d₀, d₁, hd₀, hd₁, bad, r₀, r₁⟩ | join
  · -- If the two sides decide incompatible nodes, then we get a contradiction, since both nodes are
    -- compatible with the common node on the level l.
    have fit {b : Bit.{u}} {y q} (al : N.le (σ e₂) y (D.lab ⟨a, s⟩ b).val)
        (zt : X.le e₂ z.2.val y) (rd : (P.part t₀.1).read ((e₂, w₃), y) (l, t₀.2.1))
        (r : (P.part t₀.1).read ((e₂, w₃), (D.lab ⟨a, s⟩ b).val) q) :
        (T t₀.1).ForcesCompatible ((e₂, w₃), z.2.val) q (l, t₀.2.1) := fun p hp ↦
      (P.part _).consistent (s := ((e₂, w₃), (D.lab ⟨a, s⟩ b).val)) (w := ((e₂, w₃), y))
        ⟨⟨ec.trans (ck.trans (cc₁.trans cu)), (w₃w.trans wr).trans ru⟩,
          N.trans (D.below _ _ _) (ju _)⟩ r rd ⟨le_rfl, al⟩ le_rfl (hp.trans ⟨le_rfl, zt⟩)
    exact ((fit al zt rd r₀).lower (fit al' zt' rd' r₁) (hd₀.trans_lt lα) (hd₁.trans_lt lα) _ le_rfl
      ((T _).keep (p := PosetName.condition _ (e₂, w₃) x.val)
        (r := PosetName.condition _ (e₂, w₃) z.2.val) ⟨le_rfl, zx⟩ bad)).elim
  exact ⟨X.trans zt (h.isTrue al), X.trans zt' (h.isTrue al'), fun v hv ↦
    join v (hv.trans (pairAt_mono le_rfl zx (N.refl _ _) (N.refl _ _))), ⟨_, al, zt, rd⟩, _, al',
    zt', rd'⟩

end

/-! ### Two uses of the branch lemma

In the first application a forcing Ṙ is forgotten. It is given by a U-name which is forced to be
directed closed, and C projects to U. We take the relation of Ṙ as the uniform comparison, and we
regard any two elements of Ṙ as equivalent in the true sense. Then every condition of the iteration
with the true comparison is equivalent to a condition of C. No other partial ordering stands beside
C, and W is trivial.

In the second application the true comparison is defined over a product U × K₂, where the partial
ordering K₂ of the ground model is closed.
-/

section
variable {θ τ χ κ : Cardinal.{u}} {C U Y W K V J L H L' A : Type u} [Preorder C] [Preorder U]
    [Preorder W] [Preorder J] [Preorder L] [Preorder H] [Preorder L'] {σ : Posets.Projection C U}
    {N : PosetName U Y} {X : PosetName C Y} {val : A → ElementName U Bit.{u}}

/-- Covers come back if a forcing is forgotten which is given by a U-name. Let N be a U-name which
is forced to be <τ-directed closed, and let C project to U. Suppose that C is covered by the product
of a <τ-closed partial ordering J and a partial ordering L which leaves few possible answers, that L
factors at a cardinal χ ≤ τ, and that C factors at θ ≥ τ. Suppose moreover that U adds θ many binary
sequences of length κ < χ, where there are fewer than χ addresses. If a system in V^C with fewer
than τ relations and with levels of size less than θ has a cover in the extension by C and N, then
it has a cover in V^C. -/
theorem exists_covers_of_fst [OrderTop U] (inf : ℵ₀ ≤ τ) (closed : N.IsDirectedClosed τ)
    (map : Posets.Projection (J × L) C) (onto : map.HasDenseImage) (cJ : IsLtClosed τ J)
    (few : LeavesFewAnswers τ L) (lt : τ ≤ θ) (strings : BinarySequences val (Idx κ) θ)
    (regκ : κ.IsRegular) (κχ : κ < χ) (fac : FactorsUpToProjection χ L PUnit.{u+1})
    (count : #(Address (Idx κ) A) < χ) (χτ : χ ≤ τ) (facC : FactorsUpToProjection θ C PUnit.{u+1})
    (fewK : #K < τ) (fewV : #V < θ) {T : K → IncompatibleNodes C θ V} {u : (N.pull σ).TwoStep}
    {n : Idx θ} (P : CoveringPieces (fun k ↦ (N.pull σ).fst.pull (T k)) u n) : ∃ p ≤ u.1, ∃ m,
      Nonempty (CoveringPieces (fun s : Address (Idx κ) A × K ↦ T s.2) p m) := by
  -- We compare the elements of N uniformly, and we regard all of them as equivalent in the true
  -- sense. In place of C we have to take the product of C with a trivial partial ordering.
  let h := UniformComparison.allEquivalent (σ := σ) inf closed
  let one := Projection.fst C PUnit.{u+1}
  let X := (PosetName.allEquivalent C Y).pull one
  have reg := facC.reg
  let words : Restrictions PUnit.{u+1} θ κ :=
    .ofSmall regκ.pos ((mk_lt_aleph0 _).trans_le reg.aleph0_le)
  let q : Posets.Projection (N.pull (one.comp σ)).TwoStep (N.pull σ).TwoStep := {
    toFun v := (v.1.1, v.2)
    mono _ _ l := ⟨l.1.1, l.2⟩
    lift := fun _ g l ↦ ⟨((g.1, ⟨⟩), g.2), ⟨⟨l.1, le_rfl⟩, l.2⟩, le_rfl⟩ }
  let P' : CoveringPieces (fun k ↦ (h.pull one).toTrue.pull ((X.fst.comp one).pull (T k)))
      ((u.1, ⟨⟩), u.2) n := P.along q le_rfl
  let D : CoverOfBase (.refl U) (one.comp σ) τ J L := {
    map := map.comp (projectionOfIso (OrderIso.prodUnique C PUnit.{u+1}).symm)
    onto := onto.comp (iso_onto _)
    closed := cJ
    few := few
    top _ := ⊤
    top_mono _ _ _ := le_rfl
    le_top _ := le_top
    greatest _ l := l }
  have dec : CanDecide (h.pull one) P'.part := exists_decides D
    (.allEquivalent (σ := .refl U) inf closed) le_rfl
    (isLtClosed_iff.mpr fun I _ _ n _ f _ ↦ ⟨f n.some, fun _ _ ↦ trivial⟩) reg lt fewK P'.part
  obtain ⟨⟨y, l⟩, hy⟩ := onto u.1
  obtain ⟨G, L', _, _, cG, cL, ω, ⟨g, l'⟩, hz⟩ := fac.cover l
  let π : Posets.Projection ((J × G) × L') C := ((projectionOfIso (OrderIso.prodAssoc J G L')).comp
    ((Posets.Projection.refl J).prod ω)).comp map
  have clH := closed_prod (cJ.mono χτ) cG
  obtain ⟨p, hp, m, ⟨D⟩⟩ := exists_covers (h := h) strings P' (hasNodes_of_trivial (h := h)
      (words := words) dec reg (fun _ _ _ ↦ trivial) (fun _ _ ↦ le_rfl) (fun _ _ ↦ rfl) fac.reg χτ
      (χτ.trans lt) clH ((iso_onto (OrderIso.prodUnique L' PUnit.{u+1})).cc cL) π ⟨u.2⟩ u.1 ⟨⟩)
    regκ κχ count χτ
    (χτ.trans lt) clH (isLtClosed_iff.mpr fun I _ _ n _ f _ ↦ ⟨f n.some, fun _ _ ↦ trivial⟩) facC
    (fewK.trans_le lt) fewV le_rfl (fun _ ↦ N.refl _ _) le_rfl (k₁ := (y, g)) (e₁ := l')
    ((map.mono (Prod.mk_le_mk.mpr ⟨le_rfl, hz⟩)).trans hy)
  let e : Posets.Projection C X.TwoStep := {
    toFun c := ((c, ⟨⟩), p.2)
    mono _ _ l := ⟨⟨l, le_rfl⟩, trivial⟩
    lift := fun _ v l ↦ ⟨v.1.1, l.1.1, ⟨le_rfl, le_rfl⟩, trivial⟩ }
  exact ⟨p.1.1, hp.1.1, m, ⟨D.along e (u' := p.1.1) le_rfl⟩⟩

/-- Covers come back from the uniform to the true comparison. Let the U-name N be a uniform
comparison for X, which is a name over the product of U with a partial ordering K₂ of the ground
model, and let W be a further partial ordering of the ground model, whose conditions have
restrictions. Suppose that the term forcing for X is <θ-closed, that the product of U, K₂ and W has
the θ-chain condition, and that it is covered as in `CoverOfBase`. Let τ ≤ θ and κ < χ ≤ θ, where κ
and χ are regular and there are fewer than χ addresses. Suppose moreover that U adds θ many binary
sequences of length κ, that K₂ is <χ-closed, and that U is covered by the product of a <χ-closed
partial ordering H and a partial ordering L' with the χ-chain condition, where the coordinate in L'
can be read off from a condition of U. If a system in the extension by the true comparison has fewer
than τ relations and levels of size less than θ, and if it has a cover in the extension by the
uniform comparison, then it has a cover in the extension by the true comparison. -/
theorem exists_covers_of_uniform {K₂ : Type u} [Preorder K₂] {X : PosetName (U × K₂) Y}
    (h : UniformComparison (.fst U K₂) N X θ) (reg : θ.IsRegular)
    (D : CoverOfBase (.fst U K₂) (.fst (U × K₂) W) τ J L) (lt : τ ≤ θ)
    (cX : IsLtClosed θ X.TermForcing) (words : Restrictions W θ κ)
    (cc : ChainCondition θ ((U × K₂) × W)) (strings : BinarySequences val (Idx κ) θ)
    (regκ : κ.IsRegular) (κχ : κ < χ) (count : #(Address (Idx κ) A) < χ) (regχ : χ.IsRegular)
    (χθ : χ ≤ θ) (cover : CoveredIteration H L' U) (clH : IsLtClosed χ H)
    (ccL : ChainCondition χ L') (cK₂ : IsLtClosed χ K₂) (fewK : #K < τ) (fewV : #V < θ)
    {T : K → IncompatibleNodes (X.pull (.fst (U × K₂) W)).TwoStep θ V}
    {u : (N.pull ((Projection.fst (U × K₂) W).comp (.fst U K₂))).TwoStep} {n : Idx θ}
    (P : CoveringPieces (fun k ↦ (h.pull (.fst (U × K₂) W)).toTrue.pull (T k)) u n) :
    ∃ p ≤ (h.pull (.fst (U × K₂) W)).toTrue u, ∃ m,
      Nonempty (CoveringPieces (fun s : Address (Idx κ) A × K ↦ T s.2) p m) := by
  have _ : Nonempty W := ⟨u.1.2⟩
  let π : Posets.Projection ((H × K₂) × L') (U × K₂) := {
    toFun v := (cover.onto (v.1.1, v.2), v.1.2)
    mono _ _ l := ⟨cover.onto.mono (Prod.mk_le_mk.mpr ⟨l.1.1, l.2⟩), l.1.2⟩
    lift := fun v x l ↦
      let ⟨y, hy, e⟩ := cover.onto.lift _ _ l.1
      ⟨((y.1, x.2), y.2), ⟨⟨hy.1, l.2⟩, hy.2⟩, e, le_rfl⟩ }
  have clH := closed_prod clH cK₂
  obtain ⟨c, hc, j, hj, r, hr, nodes⟩ := exists_hasNodes (h := h) (words := words) (π := π)
    (read := cover.restrict) (exists_decides D h lt (cX.mono lt) reg lt fewK P.part) reg
    (κχ.trans_le χθ) cc.fst (closed_of_directed h.closed.fixed) cover.restrict.mono
    (fun _ ↦ cover.exactLow _ _) regχ χθ χθ clH ccL u.1.1 ⟨u.2⟩ u.1.2
  obtain ⟨⟨k, e⟩, hk⟩ := cover.dense c.1
  exact exists_covers (h := h) strings P nodes regκ κχ count χθ χθ clH cX
    ⟨reg, fun c ↦ ⟨PUnit.{u+1}, U × K₂, _, _, OnePointPoset.unit_closed θ, cc,
      projectionOfIso (OrderIso.uniqueProd _ PUnit.{u+1}), (⟨⟩, c), le_rfl⟩⟩
    (fewK.trans_le lt) fewV hc hj hr (k₁ := (k, c.2)) ⟨hk, le_rfl⟩

end

end TreeProperty.PreparedCardinal
