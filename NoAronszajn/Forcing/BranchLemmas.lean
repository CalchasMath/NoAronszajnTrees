module

public import NoAronszajn.Forcing.NamesAndQuotients

/-!
# Branch lemmas: when does a quotient add no new branches?

The cofinal branch of a tree is usually found in an extension which is too large. Suppose that T is
a tree of height d in V^P, and that it has a cofinal branch in V^F, where F projects to P. When can
we conclude that T has a cofinal branch in V^P already? A lemma which answers this question is
called a branch lemma, and there is one in every proof of the tree property. We shall say, for
short, that the quotient F/P adds no new branches. This is meant in a weak sense: the branch in V^P
need not be the given one. In this chapter we prove the most basic lemma of this kind. Two more
difficult ones, where the quotient is not small, follow in PreparedCardinals/BranchLemma and in
SingularSuccessors/AmalgamatedBranches.

**The idea.** Let s and t be conditions of F over the same condition p of P. We say that they
*disagree* if s puts a node on the branch and t puts a node on a higher level on it, while p forces
that the first node is not below the second one. Suppose that disagreements are early, that is, that
there is a level n < d such that every disagreement has a copy below n: some extensions of s and t
disagree about a node on a level below n. Now we fix some node on a level m ≥ n, the *anchor*, and
we consider only conditions which have put the anchor on the branch. No two of them disagree. For
otherwise we take extensions which disagree below n. They provide two nodes on levels below n which
are both below the anchor, but which are not related to each other, and this is impossible in a
tree. So the nodes which are put on the branch by these conditions are pairwise related. They form a
cofinal branch, and this branch belongs to V^P.

Why should disagreements be early? In this chapter we consider a quotient which is a union of few
linked sets, that is, of sets any two of whose elements are compatible. We call the indices of these
sets colours. Suppose that there are fewer than d colours, and that d remains regular in V^F. For
any two colours we look at the least level at which there is a disagreement between conditions with
these colours, if there is one at all. All these levels have a common bound n < d. If s and t
disagree at any level, then two conditions with the same colours disagree below n. They are
compatible with s and t, and so we find a copy of the disagreement. In PreparedCardinals/BranchLemma
the quotient is not a union of few linked sets. There we only know that every pair of conditions has
an extension below which disagreements are early, and the branch lemma takes more work.

The argument uses only one property of a tree: two nodes below a common one are comparable.
Therefore it carries a second principle from V^F to V^P, along with branches. For every x in a set J
of fewer than τ elements let <_x be a relation on the ordinals below ξ which has this property: if i
< j < k, i <_x k and j <_x k, then i <_x j. Coherent choices are sets L i ⊆ J, for all i from some
point on, with two properties. Every L i is large, in the sense that for some finite set of pairs k
< l it contains all x which satisfy k <_x l for these pairs. And the sets cohere: if i < j and x
belongs to both L i and L j, then i <_x j. The statement that such choices exist in V^P is
`Iterations.CoherentChoicesAt P τ ξ`. Coherent choices are what is missing when we want to pass the
tree property from an algebra B to an algebra which is centered over B by few filters; see
BooleanExtensions/CoherentChoices.

We shall use branches in the following form. The nodes of our trees carry labels from a set V, and
there are fewer than d labels. So a cofinal branch contains cofinally many nodes with one and the
same label, and it is enough to know their levels. A branch is then a cofinal set of levels which
are pairwise related, and the relation between the levels is of the kind <_x which we have just
considered.

## Main definitions

* `Posets.TreelikeRelations` and `Posets.TreelikeRelations.CoherentChoices`: names for the relations
  <_x, and coherent choices for them.
* `Iterations.CoherentChoicesAt`: in V^P there are coherent choices for fewer than τ relations on ξ.
* `Iterations.PairsOver`: pairs of conditions of F over one condition of P.
* `Iterations.DisagreementsAreEarly` and `Iterations.SquareKeepsCofinality`: whatever happens to
  such pairs has a copy below one fixed ordinal. The first property says this for all pairs below
  one condition of F, and the second one for all extensions of one pair.
* `TreeName` and `TreeName.Line`: names for trees with labels in V, and cofinal branches with a
  constant label.
* `Posets.QuotientColoring`: compatibility of colours gives compatibility in the quotient.

## Main results

* `Posets.TreelikeRelations.edge_of_anchor`: conditions which have both put the anchor on the branch
  do not disagree.
* `Iterations.CoherentChoicesAt.descend`: coherent choices pass from V^F to V^P.
* `TreeName.exists_line`: a cofinal branch contains one with a constant label.
* `TreeName.descend`: cofinal branches with a constant label pass from V^F to V^P.
* `Posets.LinkedColoring.disagreementsAreEarly`: disagreements are early if the quotient is a union
  of few linked sets.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty

/-! ### Tree-like relations, and coherent choices

Only one of the axioms of a tree is needed in this chapter: two ordinals below a common upper one
are comparable. In the main application, in BooleanExtensions/CoherentChoices, x is the index of a
filter, and i <_x j says that according to this filter the nodes chosen for the levels i and j are
related.
-/

namespace Posets
variable {d : Cardinal.{u}} {P F J : Type u} [Preorder P] [Preorder F]

/-- A P-name for relations <_x on the ordinals below d, one for each x ∈ J. We read `edge p x i j`
as "p forces i <_x j". -/
structure TreelikeRelations (P J : Type u) [Preorder P] (d : Cardinal.{u}) where
  edge : P → J → Idx d → Idx d → Prop
  mono : ∀ {p q x i j}, q ≤ p → edge p x i j → edge q x i j
  /-- What holds densely below p holds at p. -/
  closed : ∀ {p x i j}, (∀ q ≤ p, ∃ r ≤ q, edge r x i j) → edge p x i j
  /-- Two ordinals which are both below a third one are comparable, as in a tree. -/
  tree : ∀ {p x i j k}, i < j → j < k → edge p x i k → edge p x j k → edge p x i j

namespace TreelikeRelations
variable (T : TreelikeRelations P J d)

/-- A finite set of pairs of ordinals below d. -/
abbrev Pairs (d : Cardinal.{u}) := Finset (Idx d × Idx d)

/-- In each pair the first ordinal is smaller than the second one. -/
def Increasing (s : Pairs d) := ∀ z ∈ s, z.1 < z.2

/-- The condition p forces i <_x j for all pairs (i, j) in the finite set s. -/
def ForcesPairs (s : Pairs d) (p : P) (x : J) := ∀ z ∈ s, T.edge p x z.1 z.2

/-- Let L be a name for a subset of J, where `L t x` is read as "t decides that x belongs to L". Say
that q can be extended to force that L is large if and only if, for some extension r of q, there is
a finite set s of increasing pairs such that r forces the following: L contains all x for which k
<_x l holds for all (k, l) in s. -/
abbrev Large (L : P → J → Prop) (q : P) : Prop :=
  ∃ r ≤ q, ∃ s, Increasing s ∧ ∀ t ≤ r, ∀ x, T.ForcesPairs s t x → ∃ w ≤ t, L w x

/-- Coherent choices, below the condition p, for the relations <_x. The name `live` gives, for each
ordinal i above `start`, a subset L i of J: `live q i x` is read as "q decides that x belongs to L
i". -/
structure CoherentChoices (p : P) where
  start : Idx d
  live : P → Idx d → J → Prop
  keep : ∀ {q r i x}, r ≤ q → live q i x → live r i x
  /-- Every set L i is large. -/
  large : ∀ q ≤ p, ∀ i, start < i → T.Large (fun r ↦ live r i) q
  /-- If i < j and x belongs to L i and to L j, then i <_x j. -/
  agree : ∀ {q i j x}, q ≤ p → start < i → i < j → live q i x → live q j x → T.edge q x i j

/-- Relations in V^P, as relations in V^F. -/
def along (π : Projection F P) : TreelikeRelations F J d where
  edge f := T.edge (π f)
  mono h e := T.mono (π.mono h) e
  closed := by
    intro f x i j h
    apply T.closed
    intro q hq
    obtain ⟨u, hu, l⟩ := π.lift f _ hq
    obtain ⟨v, hv, e⟩ := h u hu
    exact ⟨π v, (π.mono hv).trans l, e⟩
  tree l h e g := T.tree l h e g

/-- If p does not force i <_x j, then some extension of p excludes it. -/
theorem absent {p : P} {x : J} {i j : Idx d} (h : ¬ T.edge p x i j) :
    ∃ q ≤ p, ∀ r ≤ q, ¬ T.edge r x i j := by
  by_contra! k
  exact h (T.closed k)

variable {T}

/-- The intersection of two large sets is large. -/
theorem Large.inter {L L' : P → J → Prop} {q : P} (h : T.Large L q) (h' : ∀ r ≤ q, T.Large L' r)
    (keep : ∀ {r t x}, t ≤ r → L r x → L t x) : T.Large (fun r x ↦ L r x ∧ L' r x) q := by
  obtain ⟨r, hr, s, hs, a⟩ := h
  obtain ⟨r', hr', s', hs', a'⟩ := h' r hr
  refine ⟨r', hr'.trans hr, s ∪ s', fun z hz ↦ (Finset.mem_union.mp hz).elim (hs z) (hs' z),
    fun t ht x e ↦ ?_⟩
  obtain ⟨w, hw, l⟩ := a t (ht.trans hr') x fun z hz ↦ e z (Finset.mem_union_left _ hz)
  obtain ⟨w', hw', l'⟩ :=
    a' w (hw.trans ht) x fun z hz ↦ T.mono hw (e z (Finset.mem_union_right _ hz))
  exact ⟨w', hw'.trans hw, keep hw' l, l'⟩

/-- Let L be a name for a large set in V^F, below f. In V^P we consider the set of all x which some
condition of the quotient below f puts into L. This set is large as well. -/
theorem Large.push {π : Projection F P} {L : F → J → Prop} {f : F} {q : P} (hq : q ≤ π f)
    (h : ∀ g ≤ f, (T.along π).Large L g) : T.Large (fun p x ↦ ∃ s ≤ f, p ≤ π s ∧ L s x) q := by
  obtain ⟨g, gf, e⟩ := π.lift f q hq
  obtain ⟨r, hr, s, hs, a⟩ := h g gf
  refine ⟨π r, (π.mono hr).trans e, s, hs, fun p hp x c ↦ ?_⟩
  obtain ⟨t, ht, l⟩ := π.lift r p hp
  obtain ⟨w, hw, k⟩ := a t ht x fun z hz ↦ T.mono l (c z hz)
  exact ⟨π w, (π.mono hw).trans l, w, hw.trans (ht.trans (hr.trans gf)), le_rfl, k⟩

end TreelikeRelations

end Posets

namespace Iterations
open Posets
variable {τ ξ : Cardinal.{u}}

/-- Say that there are coherent choices in V^P for fewer than τ relations on ξ if and only if the
following holds. If fewer than τ relations on the ordinals below ξ are given by names, then every
condition has an extension below which there are coherent choices for them. -/
def CoherentChoicesAt (P : Type u) [Preorder P] (τ ξ : Cardinal.{u}) :=
  ∀ (J : Type u), #J < τ → ∀ (T : TreelikeRelations P J ξ) (p : P), ∃ q ≤ p,
    Nonempty (T.CoherentChoices q)

end Iterations

/-! ### Pairs of conditions over one condition, and the anchor

The partial ordering `PairsOver π` consists of pairs of conditions of F over one condition of P; so
it adds two generic objects for the quotient which are mutually generic over V^P. We are interested
in quotients with the property that whatever happens to such a pair at some ordinal below ξ has a
copy, for an extension of the pair, below one fixed ordinal. There are two versions of this
property.

We apply it to disagreements about branches. Suppose that the conditions of F put ordinals on
branches of given relations. If every disagreement of a pair has a copy below n, then there is no
disagreement at all between conditions which have both put an ordinal m ≥ n on the same branch. This
ordinal is the anchor.
-/

namespace Iterations
open Posets
variable {P F : Type u} [Preorder P] [Preorder F]

/-- Two conditions of F which lie over one condition of P. This partial ordering adds two mutually
generic objects for the quotient F/P over V^P. -/
abbrev PairsOver (π : Projection F P) :=
  {z : P × F × F // z.1 ≤ π z.2.1 ∧ z.1 ≤ π z.2.2}

/-- Let D be a relation, kept by extensions, between pairs of conditions as in `PairsOver`, elements
x of a set of size less than τ, and ordinals below ξ. It is required that every pair has an
extension t, together with a bound n < ξ, such that whenever D v x i holds for some v ≤ t and some i
< ξ, then D w x j holds for some extension w of v and some j < n. Intuitively, then, forcing with
the square of the quotient F/P over V^P does not make the cofinality of ξ smaller than τ. -/
def SquareKeepsCofinality (π : Projection F P) (τ ξ : Cardinal.{u}) :=
  ∀ J : Type u, #J < τ → ∀ D : PairsOver π → J → Idx ξ → Prop,
    (∀ {v w x i}, w ≤ v → D v x i → D w x i) →
    ∀ u, ∃ t ≤ u, ∃ n, ∀ v ≤ t, ∀ x i, D v x i → ∃ w ≤ v, ∃ j < n, D w x j

/-- Say that the projection ρ from F to P has the property `DisagreementsAreEarly` at (τ,ξ) if and
only if the following holds. Let D be a relation, kept by extensions, between pairs of conditions as
in `Iterations.PairsOver`, elements x of a set of size less than τ, and ordinals below ξ. Then every
condition u of F has an extension r, together with a bound n < ξ, such that for every pair v of
conditions which both extend r: if D holds for v, x and some i < ξ, then it holds for x, some
extension of v and some j ≤ n. Compare this with `Iterations.SquareKeepsCofinality`, where we start
with a pair and extend it. Here one condition r controls all pairs below it. -/
def DisagreementsAreEarly (ρ : Projection F P) (τ ξ : Cardinal.{u}) :=
  ∀ J : Type u, #J < τ → ∀ D : PairsOver ρ → J → Idx ξ → Prop,
    (∀ {v w x i}, w ≤ v → D v x i → D w x i) → ∀ u, ∃ r ≤ u, ∃ n, ∀ v : PairsOver ρ,
      v.val.2.1 ≤ r → v.val.2.2 ≤ r → ∀ x i, D v x i → ∃ w ≤ v, ∃ j ≤ n, D w x j

end Iterations

namespace Posets.TreelikeRelations
open Iterations
variable {d : Cardinal.{u}} {P F J : Type u} [Preorder P] [Preorder F] {π : Projection F P}
    (T : TreelikeRelations P J d) {live : F → Idx d → J → Prop}

/-- Read `live f i x` as "f puts the ordinal i on the branch with the index x". Say that a pair of
conditions f and g over p disagrees about x at the ordinal j if and only if f puts some i < j on the
branch and g puts j on it, while p forces that i <_x j is false. -/
def Disagree (live : F → Idx d → J → Prop) (w : PairsOver π) (x : J) (j : Idx d) : Prop :=
  ∃ i < j, (∀ p ≤ w.val.1, ¬T.edge p x i j) ∧ live w.val.2.1 i x ∧ live w.val.2.2 j x

variable {T}

/-- Extensions of a pair disagree as well. -/
theorem Disagree.mono (keep : ∀ {q r i x}, r ≤ q → live q i x → live r i x) {v w : PairsOver π}
    {x : J} {j : Idx d} (l : w ≤ v) : T.Disagree live v x j → T.Disagree live w x j :=
  fun ⟨i, ij, no, a, b⟩ ↦ ⟨i, ij, fun p hp ↦ no p (hp.trans l.1), keep l.2.1 a, keep l.2.2 b⟩

/-- The anchor. Let the ordinals which a condition below u puts on a branch be related, and let w be
a pair of conditions below u, both of which have put the ordinal m on the branch x. Suppose that
every disagreement of a pair below w has a copy at an ordinal less than m, for an extension of this
pair. Then the pair w does not disagree. For a copy of a disagreement would give two ordinals below
m which are both related to m, but not to each other. -/
theorem edge_of_anchor (keep : ∀ {q r i x}, r ≤ q → live q i x → live r i x) {u : F}
    (agree : ∀ {q i j x}, q ≤ u → i < j → live q i x → live q j x → T.edge (π q) x i j)
    {w : PairsOver π} (w₁ : w.val.2.1 ≤ u) (w₂ : w.val.2.2 ≤ u) {x : J} {i j m : Idx d}
    (copy : ∀ v ≤ w, T.Disagree live v x j → ∃ v' ≤ v, ∃ j' < m, T.Disagree live v' x j')
    (ij : i < j) (s : live w.val.2.1 m x) (hi : live w.val.2.1 i x) (t : live w.val.2.2 m x)
    (hj : live w.val.2.2 j x) : T.edge w.val.1 x i j := by
  by_contra bad
  obtain ⟨q, hq, no⟩ := T.absent bad
  obtain ⟨v, l, j', jm, i', ij', ban, a, b⟩ := copy
    ⟨(q, w.val.2), hq.trans w.2.1, hq.trans w.2.2⟩ ⟨hq, le_rfl⟩ ⟨i, ij, no, hi, hj⟩
  exact ban _ le_rfl (T.tree ij' jm
    (T.mono v.2.1 (agree (l.2.1.trans w₁) (ij'.trans jm) a (keep l.2.1 s)))
    (T.mono v.2.2 (agree (l.2.2.trans w₂) jm b (keep l.2.2 t))))

end Posets.TreelikeRelations

/-! ### Coherent choices descend

Let coherent choices be given in V^F for relations of V^P. We put x into the set for i, in V^P, if
it can be put into the sets for i and for the anchor, on both sides of a pair below which all
disagreements have copies below the anchor.
-/

namespace Iterations
open Posets TreelikeRelations
variable {τ ξ : Cardinal.{u}} {P F J : Type u} [Preorder P] [Preorder F] {π : Projection F P}

/-- Let ξ be infinite, let any number of relations on ξ be given in V^P, and suppose that there are
coherent choices for them in V^F, below u. Suppose that whatever happens to pairs below some pair t
≤ (u,u) has a copy below one fixed ordinal. Then there are coherent choices in V^P, below some
extension of the image of u. -/
theorem _root_.TreeProperty.Posets.TreelikeRelations.CoherentChoices.descend
    {T : TreelikeRelations P J ξ} {u : F} (S : (T.along π).CoherentChoices u) (inf : ℵ₀ ≤ ξ)
    (pair : ∀ D : PairsOver π → J → Idx ξ → Prop, (∀ {v w x i}, w ≤ v → D v x i → D w x i) →
      ∃ t ≤ (⟨(π u, u, u), le_rfl, le_rfl⟩ : PairsOver π), ∃ n,
        ∀ v ≤ t, ∀ x i, D v x i → ∃ w ≤ v, ∃ j ≤ n, D w x j) :
    ∃ p ≤ π u, Nonempty (T.CoherentChoices p) := by
  let live (q : F) (i : Idx ξ) (x : J) := S.start < i ∧ S.live q i x
  have keep {q r i x} (l : r ≤ q) (h : live q i x) : live r i x := ⟨h.1, S.keep l h.2⟩
  obtain ⟨t, tu, n, copy⟩ := pair (T.Disagree live) (Disagree.mono (live := live) keep)
  -- The anchor is an ordinal m above n and above the start of the given choices.
  have _ := Cardinal.noMaxOrder inf
  obtain ⟨m, hm⟩ := exists_gt (max S.start n)
  obtain ⟨sm, nm⟩ := max_lt_iff.mp hm
  let side (f : F) (i : Idx ξ) (p : P) (x : J) := ∃ s ≤ f, p ≤ π s ∧ S.live s m x ∧ S.live s i x
  have mono {f i p q x} (l : q ≤ p) (h : side f i p x) : side f i q x :=
    h.imp fun _ h ↦ ⟨h.1, l.trans h.2.1, h.2.2⟩
  have large {f} (fu : f ≤ u) {i} (mi : m < i) {q} (hq : q ≤ π f) : T.Large (side f i) q :=
    .push hq fun g gf ↦ (S.large g (gf.trans fu) m sm).inter
      (fun r hr ↦ S.large r (hr.trans (gf.trans fu)) i (sm.trans mi)) S.keep
  refine ⟨t.val.1, tu.1, ⟨m, fun p i x ↦ side t.val.2.1 i p x ∧ side t.val.2.2 i p x,
    fun l h ↦ ⟨mono l h.1, mono l h.2⟩, fun q hq i mi ↦ (large tu.2.1 mi (hq.trans t.2.1)).inter
      (fun r hr ↦ large tu.2.2 mi (hr.trans (hq.trans t.2.2))) mono, ?_⟩⟩
  rintro q i j x hq mi ij ⟨⟨a, ta, qa, a₁, a₂⟩, _⟩ ⟨_, b, tb, qb, b₁, b₂⟩
  refine edge_of_anchor (T := T) (live := live) keep (fun hq l a b ↦ S.agree hq a.1 l a.2 b.2)
    (w := ⟨(q, a, b), qa, qb⟩) (ta.trans tu.2.1) (tb.trans tu.2.2) (fun v hv e ↦ ?_) ij ⟨sm, a₁⟩
    ⟨sm.trans mi, a₂⟩ ⟨sm, b₁⟩ ⟨sm.trans (mi.trans ij), b₂⟩
  obtain ⟨v', hv', j', l, e⟩ := copy v ⟨hv.1.trans hq, hv.2.1.trans ta, hv.2.2.trans tb⟩ x j e
  exact ⟨v', hv', j', l.trans_lt nm, e⟩

/-- Let the image of π be dense, let ξ be infinite, and suppose that π has the property
`DisagreementsAreEarly`. If there are coherent choices in V^F for fewer than τ relations on ξ, then
this is also true in V^P. -/
theorem CoherentChoicesAt.descend (h : CoherentChoicesAt F τ ξ) (onto : π.HasDenseImage)
    (inf : ℵ₀ ≤ ξ) (early : DisagreementsAreEarly π τ ξ) : CoherentChoicesAt P τ ξ := by
  intro J few T p
  obtain ⟨u, hu⟩ := onto p
  obtain ⟨q, l, ⟨S⟩⟩ := h J few (T.along π) u
  obtain ⟨r, k, c⟩ := S.descend inf fun D mono ↦ by
    obtain ⟨r, hr, n, g⟩ := early J few D mono q
    exact ⟨⟨(π r, r, r), le_rfl, le_rfl⟩, ⟨π.mono hr, hr, hr⟩, n, fun v hv ↦ g v hv.2.1 hv.2.2⟩
  exact ⟨r, (k.trans (π.mono l)).trans hu, c⟩

end Iterations

/-! ### Trees, and cofinal branches with a constant label

We consider names for trees of height d with labels in V. All that we require is that the relation
is transitive, and that of two nodes below a common one, on different levels, the lower one is below
the higher one. Suppose that d remains regular, and that there are fewer than d labels. Then a
cofinal branch contains cofinally many nodes with one and the same label. So we may restrict
ourselves to branches along which the label is constant, and such a branch is given by a set of
levels. The nodes with a fixed label form a tree-like relation between the levels, and so we may
apply the lemma on the anchor.
-/

section
open Posets Iterations
variable {τ d : Cardinal.{u}} {P F V : Type u} [Preorder P] [Preorder F]

/-- A name, below the condition c, for a cofinal set of ordinals below d. -/
structure CofinalSet (P : Type u) [Preorder P] (d : Cardinal.{u}) (c : P) where
  live : P → Idx d → Prop
  mono : ∀ {r s i}, s ≤ r → live r i → live s i
  high : ∀ r ≤ c, ∀ i, ∃ s ≤ r, ∃ k, i < k ∧ live s k

/-- Let P preserve the regularity of d, and let fewer than d names for sets of ordinals below d be
given. If the union of these sets is forced to be cofinal, then one of them is forced to be cofinal,
below some condition. -/
theorem exists_cofinal (safe : PosetPreservesRegular P d) {X : Type u} (few : #X < d) {c : P}
    (live : P → X → Idx d → Prop) (mono : ∀ {r s x i}, s ≤ r → live r x i → live s x i)
    (high : ∀ r ≤ c, ∀ i, ∃ s ≤ r, ∃ x k, i < k ∧ live s x k) :
    ∃ r ≤ c, ∃ x, ∀ s ≤ r, ∀ i, ∃ t ≤ s, ∃ k, i < k ∧ live t x k := by
  by_contra! no
  have ends (x : X) : ∃ n : ElementName P (Idx d), ∀ r ≤ c, ∀ i, n.read r i →
      ∀ s ≤ r, ∀ k, i < k → ¬live s x k :=
    ElementName.choose_below c (fun r i ↦ ∀ s ≤ r, ∀ k, i < k → ¬live s x k)
      (fun r hr ↦ no r hr x) fun l h s hs ↦ h s (hs.trans l)
  choose n hn using ends
  obtain ⟨b, hb⟩ := exists_name_above safe few n
  obtain ⟨r, hr, i, hi⟩ := b.dense c
  obtain ⟨s, hs, x, k, ik, l⟩ := high r hr i
  obtain ⟨t, ht, m, hm⟩ := (n x).dense s
  exact hn x t (ht.trans (hs.trans hr)) m hm t le_rfl k
    ((hb x t m i hm (b.mono (ht.trans hs) hi)).trans ik) (mono ht l)

/-- A P-name for a tree of height d with labels in V. We read `edge c x y` as "c forces that the
node x is below the node y". Of two nodes below a common one, the node on the lower level is below
the other one. Nothing is said about which nodes exist. -/
structure TreeName (P V : Type u) [Preorder P] (d : Cardinal.{u}) where
  edge : P → TreeNode d V → TreeNode d V → Prop
  mono : ∀ {c r x y}, r ≤ c → edge c x y → edge r x y
  trans : ∀ {c x y z}, edge c x y → edge c y z → edge c x z
  compare : ∀ {c x y z}, x.1 < y.1 → edge c x z → edge c y z → edge c x y

namespace TreeName
variable (N : TreeName P V d)

/-- A cofinal branch with the constant label v, forced by c: a name for a cofinal set of levels i
such that the nodes (i,v) are related to each other. -/
structure Line (c : P) (v : V) extends CofinalSet P d c where
  edge : ∀ {r i k}, r ≤ c → i < k → live r i → live r k → ∃ s ≤ r, N.edge s (i, v) (k, v)

/-- A P-name for a tree, considered as an F-name. -/
def along (π : Projection F P) : TreeName F V d where
  edge f := N.edge (π f)
  mono h := N.mono (π.mono h)
  trans := N.trans
  compare l := N.compare l

/-- Let P preserve the regularity of d, and let there be fewer than d labels. If c forces that some
set of nodes reaches arbitrarily high levels, and that any two of these nodes lie below a common
one, then some extension of c forces a cofinal branch with a constant label. -/
theorem exists_line (safe : PosetPreservesRegular P d) (few : #V < d) {c : P}
    (live : P → TreeNode d V → Prop) (mono : ∀ {r s x}, s ≤ r → live r x → live s x)
    (high : ∀ r ≤ c, ∀ i, ∃ s ≤ r, ∃ x, i < x.1 ∧ live s x)
    (joint : ∀ {r x y}, r ≤ c → live r x → live r y →
      ∃ s ≤ r, ∃ z, N.edge s x z ∧ N.edge s y z) : ∃ r ≤ c, ∃ v, Nonempty (N.Line r v) := by
  obtain ⟨r, hr, v, h⟩ := exists_cofinal safe few (fun s v i ↦ live s (i, v)) mono fun r hr i ↦
    let ⟨s, hs, x, ix, l⟩ := high r hr i; ⟨s, hs, x.2, x.1, ix, l⟩
  refine ⟨r, hr, v, ⟨⟨fun s i ↦ live s (i, v), mono, h⟩, fun hs ik x y ↦ ?_⟩⟩
  obtain ⟨t, ht, z, e, f⟩ := joint (hs.trans hr) x y
  exact ⟨t, ht, N.compare ik e f⟩

open TreelikeRelations

/-- The relation between the nodes with the label x, as a relation between levels: p forces that the
level i is below j if the node (i,x) is below (j,x), densely below p. -/
def relation (T : TreeName P V d) (x : V) : TreelikeRelations P PUnit.{u+1} d where
  edge p _ i j := ∀ q ≤ p, ∃ r ≤ q, T.edge r (i, x) (j, x)
  mono l h q hq := h q (hq.trans l)
  closed h q hq := by
    obtain ⟨r, hr, e⟩ := h q hq
    obtain ⟨s, hs, k⟩ := e r le_rfl
    exact ⟨s, hs.trans hr, k⟩
  tree l _ h g q hq := by
    obtain ⟨r, hr, e⟩ := h q hq
    obtain ⟨s, hs, k⟩ := g r (hr.trans hq)
    exact ⟨s, hs.trans hr, T.compare l (T.mono hs e) k⟩

/-- (Branch lemma.) Let π be a projection from F to P for which disagreements are early at (τ,d),
where τ > 1. If a tree in V^P has a cofinal branch with a constant label in V^F, then it has one in
V^P with the same label. -/
theorem descend {π : Projection F P} {T : TreeName P V d} {u : F} {x : V}
    (S : (T.along π).Line u x) (early : DisagreementsAreEarly π τ d) (one : 1 < τ) :
    ∃ p ≤ π u, Nonempty (T.Line p x) := by
  let live (q : F) (i : Idx d) (_ : PUnit.{u+1}) := S.live q i
  -- After we extend u to r, every disagreement has a copy up to a fixed level n.
  obtain ⟨r, hr, n, copy⟩ := early PUnit.{u+1} (by simpa using one) ((T.relation x).Disagree live)
    (Disagree.mono (live := live) S.mono) u
  -- The anchor is a level m above n which some b ≤ r puts on the branch. As the branch in V^P we
  -- take all levels which are put on the branch by a condition below b in the quotient.
  obtain ⟨b, br, m, nm, o⟩ := S.high r hr n
  have bu := br.trans hr
  refine ⟨π b, π.mono bu, ⟨⟨fun p i ↦ ∃ s ≤ b, p ≤ π s ∧ S.live s i,
    fun l ⟨s, hs, p, e⟩ ↦ ⟨s, hs, l.trans p, e⟩, fun p hp i ↦ ?_⟩, ?_⟩⟩
  · obtain ⟨s, hs, k⟩ := π.lift b p hp
    obtain ⟨t, ht, j, ij, e⟩ := S.high s (hs.trans bu) i
    exact ⟨π t, (π.mono ht).trans k, j, ij, t, ht.trans hs, le_rfl, e⟩
  rintro p i j _ ij ⟨s, hs, ps, e⟩ ⟨t, ht, pt, g⟩
  refine edge_of_anchor (T := T.relation x) (live := live) S.mono (fun hq l a b p hp ↦ ?_)
    (w := ⟨(p, s, t), ps, pt⟩) (x := ⟨⟩) (hs.trans bu) (ht.trans bu) (fun v hv e ↦ ?_) ij
    (S.mono hs o) e (S.mono ht o) g p le_rfl
  · obtain ⟨q, hq', k⟩ := π.lift _ p hp
    obtain ⟨r, hr, e⟩ := S.edge (hq'.trans hq) l (S.mono hq' a) (S.mono hq' b)
    exact ⟨π r, (π.mono hr).trans k, e⟩
  obtain ⟨v', hv', j', l, e⟩ :=
    copy v (hv.2.1.trans (hs.trans br)) (hv.2.2.trans (ht.trans br)) _ j e
  exact ⟨v', hv', j', l.trans_lt nm, e⟩

end TreeName

end

/-! ### Bounding disagreements in the square of a quotient

A pair of colours describes the two sides of a potential disagreement. To obtain a common
bound it suffices to find an early occurrence with compatible colours on both sides. For a
linked cover we can require the colours to be equal.
-/

namespace Posets
open Iterations
variable {μ d : Cardinal.{u}} {P K F J : Type u} [Preorder P] [Preorder F] {B : Type u}
    [CompleteBooleanAlgebra B]

/-- Let F preserve the regularity of d, and let R v k j be a relation between conditions, elements k
of a set of size less than d, and levels j < d. Then every u has an extension r, and there is a
level i, such that for each instance R v k j with v ≤ r, at any level j, some condition t compatible
with v has an instance R t k l with the same k at a level l < i. The relation need not be kept by
extensions. -/
theorem early (b : CompletionMap F B) (reg : PreservesRegular B d) (few : #K < d) (u : F)
    (R : F → K → Idx d → Prop) :
    ∃ r ≤ u, ∃ i, ∀ v ≤ r, ∀ k j, R v k j → ∃ w, w ≤ v ∧ ∃ t, w ≤ t ∧ ∃ l < i, R t k l := by
  -- Let f k i be the Boolean value of the statement that k has an instance at the level i,
  -- and let g k i be the Boolean value of the statement that i is the least such level.
  let f (k : K) (i : Idx d) := event b (fun p ↦ R p k i)
  let g (k : K) := firstPart (f k)
  have bound := reg _ few g (firstPart_single f)
  -- Since F preserves the regularity of d, some condition r decides a bound i for all these
  -- least levels.
  obtain ⟨r, hr, i, k⟩ := exists_le_component b (belowValue g) (le_top.trans bound.ge : b u ≤ _)
  refine ⟨r, hr, i, ?_⟩
  intro v hv x j e
  -- Let an instance of x at v be given. Then some extension of v decides the least level l < i with
  -- an instance of x, and it is compatible with such an instance.
  have h : b v ≤ ⨆ y, g x y :=
    ((event_of b e : b v ≤ f x j).trans (le_iSup (f x) j)).trans_eq (firstPart_sup _).symm
  obtain ⟨t, ht, l, p⟩ := exists_le_component b _ h
  have lt : l < i := by
    by_contra! le
    have off := (b.monotone (ht.trans hv)).trans (k.trans (bound_at g x le))
    exact b.ne_bot _ (le_bot_iff.mp ((le_inf off p).trans_eq (compl_inf_self _)))
  have a : b t ≤ event b (fun u ↦ R u x l) := p.trans (firstPart_le (f x) l)
  obtain ⟨s, hs, y, hsy⟩ := exists_le_component b _ a
  obtain ⟨w, hw, wy⟩ := b.inf_ne_bot_iff.mp (b.inf_ne_bot_of_le hsy)
  exact ⟨w, hw.trans (hs.trans ht), y.val, wy, l, lt, y.property⟩

/-- Conditions in the quotient are assigned colours from K. A pair of related colours allows
a common extension, still in the quotient. The colour of x may depend on the witness v that
its image lies in the generic filter. -/
structure QuotientColoring (π : Projection F P) (rel : K → K → Prop) where
  paint : F → F → K
  merge : ∀ {v t w x y}, w ≤ v → w ≤ t → π v ≤ π x → π t ≤ π y →
    rel (paint v x) (paint t y) → ∃ z, z ≤ x ∧ z ≤ y ∧ π w ≤ π z

/-- A bound for the first occurrences of compatible pairs of colours suffices for both
descent arguments. We use equality for linked pieces and compatibility for literal terms. -/
theorem QuotientColoring.early_of_bound {τ : Cardinal.{u}} {π : Projection F P}
    {rel : K → K → Prop} (h : QuotientColoring π rel)
    (bound : ∀ J : Type u, #J < τ → ∀ u : F, ∀ R : F → J × K × K → Idx d → Prop,
      ∃ r ≤ u, ∃ n, ∀ v ≤ r, ∀ k i, R v k i →
        ∃ w ≤ v, ∃ t, w ≤ t ∧ ∃ j < n, ∃ a b, rel k.2.1 a ∧ rel k.2.2 b ∧ R t (k.1, a, b) j) :
    DisagreementsAreEarly π τ d := by
  intro J small D mono u
  obtain ⟨r, hr, n, g⟩ := bound J small u fun r k i ↦
    ∃ w : PairsOver π, π r ≤ w.val.1 ∧ D w k.1 i ∧
      h.paint r w.val.2.1 = k.2.1 ∧ h.paint r w.val.2.2 = k.2.2
  refine ⟨r, hr, n, fun v v₁ _ x i e ↦ ?_⟩
  obtain ⟨r', l, rv⟩ := π.lift r _ (v.2.1.trans (π.mono v₁))
  obtain ⟨o, or, t, ot, j, jn, _, _, c, c', w, tw, e', rfl, rfl⟩ :=
    g r' l (x, _, _) i ⟨v, rv, e, rfl, rfl⟩
  obtain ⟨a, av, aw, oa⟩ := h.merge or ot (rv.trans v.2.1) (tw.trans w.2.1) c
  obtain ⟨a', av', aw', oa'⟩ := h.merge or ot (rv.trans v.2.2) (tw.trans w.2.2) c'
  exact ⟨⟨(π o, a, a'), oa, oa'⟩, ⟨(π.mono or).trans rv, av, av'⟩, j, jn.le,
    mono ⟨(π.mono ot).trans tw, aw, aw'⟩ e'⟩

/-- A linked cover of the quotient, with pieces indexed by K. -/
abbrev LinkedColoring (π : Projection F P) (K : Type u) := QuotientColoring π (@Eq K)

/-- At a successor μ⁺, at most μ linked pieces suffice. -/
theorem LinkedColoring.disagreementsAreEarly {π : Projection F P} (h : LinkedColoring π K)
    (inf : ℵ₀ ≤ μ) (few : #K ≤ μ) (safe : PosetPreservesRegular F (succ μ)) :
    DisagreementsAreEarly π μ (succ μ) := by
  refine h.early_of_bound fun J small u R ↦ ?_
  obtain ⟨r, hr, n, g⟩ := early (toCompletion F) safe
    ((prod_bound inf small.le (prod_bound inf few few)).trans_lt (lt_succ μ)) u R
  refine ⟨r, hr, n, fun v l k i a ↦ ?_⟩
  obtain ⟨w, wv, t, wt, j, hj, b⟩ := g v l k i a
  exact ⟨w, wv, t, wt, j, hj, _, _, rfl, rfl, b⟩

end Posets

end TreeProperty
