module

public import NoAronszajn.Forcing.BranchLemmas
public import NoAronszajn.LargeCardinals.Measures

/-!
# Lifting an elementary embedding, and the tree property

How do we show that the tree property holds at ξ in an extension V^P? The classical argument has two
halves. Let T be a P-name for a tree of height ξ with small levels, and let j be an elementary
embedding with critical point ξ, as it is given by a normal fine measure. First we lift j to V^P.
For this we need a generic object for j(P), and in general we find it only in a further extension
V^F, where F projects to P. In V^F we look at a node of j(T) on the level ξ. Its predecessors form a
cofinal branch of T. The second half of the argument is a branch lemma: one shows that the quotient
F/P cannot add a new branch to T. It has nothing to do with the embedding.

This chapter contains the first half, and it shows how the second half is used. We do not stop at
the tree property itself. Since the forcing will be continued, we need two principles at ξ which are
more robust. One of them is the tree property for systems of height ξ with fewer than τ relations,
as it is defined in Forcing/SystemsAndTrees; a tree is a system with a single relation. The other
one is the existence of coherent choices, which are defined in Forcing/BranchLemmas.

**The idea.** We do not speak about generic filters for j(P). An element of j(P) is represented by a
function z ↦ r_z from the set Z, on which the measure lives, to P. All we have to know about the
lifting is when such an element lies below the image of a condition k of F. This can be expressed as
a relation between k, the point z and the value r = r_z, and the following three properties say that
F adds a generic filter for j(P) which contains the image of the one for P. First, what lies below
the image of k lies below the projection of k to P. Secondly, there is something below the image of
k. Thirdly, whenever an element of j(P) lies below the image of k, then some extension of k forces
it into the generic filter. The structure `Iterations.EmbeddingLifts` consists of a relation with
these properties. If the reader prefers, it is a way to say that the embedding lifts to V^P and that
the lifting exists in V^F.

Liftings for several partial orderings can be combined. This is clear for products. More generally,
let A and B be two partial orderings which project to a small partial ordering M, and suppose that
the embedding lifts to V^A and to V^B. Then it lifts to the extension by the product of A and B over
M, since the embedding does not move M (`Iterations.EmbeddingLifts.productOver`).

The branch lemmas enter as hypotheses. For a single tree we would ask that F/P adds no new branches.
For systems the situation is more subtle. In V^F the predecessors of our node on the level ξ may be
related to it by different relations. So we do not get a branch, but only pieces of branches, one
for each relation, which together meet all levels. We say that they *cover* the system. What we need
is a way from such a cover in V^F to a branch in V^P, for one of the relations. If disagreements are
early for the projection from F to P, in the sense of Forcing/BranchLemmas, then we find it already
here (`Iterations.exists_branch_of_covers`): one of the pieces is cofinal, provided that ξ is still
regular in V^F, and so it is as good as a branch. In general more work is required. This is the
subject of PreparedCardinals/BranchLemma. For coherent choices the hypothesis concerns pairs of
conditions of F over one condition of P. It is `Iterations.SquareKeepsCofinality` and says, roughly,
that whatever two such conditions disagree about, they do so already below one fixed level.

## Main definitions

* `Iterations.EmbeddingLifts`: the embedding lifts to V^P, and the lifting exists in V^F.
* `Iterations.LiftsWithFactor`: the same, where the lifting exists in the extension by P × Q.
* `Iterations.IsProductOver`: the product of two partial orderings over a third one.
* `BranchLemmas.BranchPiece`, `BranchLemmas.CoveringPieces`: a piece of a branch; for each of
  several relations a piece of a branch, such that together they meet all high levels.

## Main results

* `Iterations.EmbeddingLifts.ForcesInImage.select`: if one of fewer than ξ properties can be reached
  in the extension by j(P), then some condition forces one of them.
* `Iterations.LiftsWithFactor.small`, `Iterations.LiftsWithFactor.pi`,
  `Iterations.EmbeddingLifts.prod`, `Iterations.EmbeddingLifts.productOver`: small partial
  orderings, and products.
* `Iterations.exists_branch_of_covers`: from a cover to a branch, if disagreements are early.
* `Iterations.EmbeddingLifts.treeProperty`: if every cover in V^F gives a branch in V^P, then V^P
  has the tree property for systems at (τ,ξ).
* `Iterations.EmbeddingLifts.coherentChoices`: under the hypothesis on pairs, V^P has coherent
  choices at (τ,ξ).
-/

@[expose] public section

open Cardinal Set
universe u
noncomputable section

namespace TreeProperty
open Posets

/-! ### Pieces of branches

Let a system with several relations be given. In V^F we shall find a node above all levels, but its
predecessors on different levels may be related to it by different relations. So a single relation
gives only a piece of a branch, a consistent set of nodes which need not meet all levels. A cover
consists of one piece for each relation, such that every level above some fixed one is met by one of
the pieces.
-/

namespace BranchLemmas
variable {ξ : Cardinal.{u}} {K P F V : Type u} [Preorder P] [Preorder F] {ρ : Projection F P}
    {u : F} {T : IncompatibleNodes P ξ V}

/-- A piece of a branch, below the condition u: a name for a set of nodes, no two of which are
incompatible. -/
structure BranchPiece (T : IncompatibleNodes P ξ V) (u : P) where
  read : P → TreeNode ξ V → Prop
  mono : ∀ {p q x}, q ≤ p → read p x → read q x
  ok : ∀ {p x y}, p ≤ u → read p x → read p y → ¬ T.bad p x y

/-- A cover: for each of the relations T k a piece of a branch, below the condition u, such that
every level above n is met by one of the pieces. -/
structure CoveringPieces (T : K → IncompatibleNodes P ξ V) (u : P) (n : Idx ξ) where
  part : ∀ k, BranchPiece (T k) u
  dense : ∀ s ≤ u, ∀ i > n, ∃ t ≤ s, ∃ k v, (part k).read t (i, v)

/-- A cover in V^F is also a cover in every larger extension. -/
def CoveringPieces.along {F' : Type u} [Preorder F']
    {T : K → IncompatibleNodes F ξ V} {u : F} {n : Idx ξ} (W : CoveringPieces T u n)
    (q : Posets.Projection F' F) {u' : F'} (hu : q u' ≤ u) :
    CoveringPieces (fun k ↦ q.pull (T k)) u' n where
  part k := {
    read := fun f ↦ (W.part k).read (q f)
    mono := fun l ↦ (W.part k).mono (q.mono l)
    ok := fun l ↦ (W.part k).ok ((q.mono l).trans hu) }
  dense s hs i hi := by
    obtain ⟨t, ht, k, v, r⟩ := W.dense (q s) ((q.mono hs).trans hu) i hi
    obtain ⟨s', hs', e⟩ := q.lift s t ht
    exact ⟨s', hs', k, v, (W.part k).mono e r⟩

namespace BranchPiece
variable (R : BranchPiece (ρ.pull T) u) {p : P} {s t : F} {x y : TreeNode ξ V}

/-- The conditions s and t decide nodes on levels up to i which are incompatible, as forced by p. -/
def Cross (s t : F) (p : P) (i : Idx ξ) :=
  ∃ x y, x.1 ≤ i ∧ y.1 ≤ i ∧ T.bad p x y ∧ R.read s x ∧ R.read t y

/-- Nodes which are decided by s and by t are not incompatible, if s and t are extended by one
condition over p. -/
theorem consistent (su : s ≤ u) (a : R.read s x) (b : R.read t y) {w : F} (ws : w ≤ s) (wt : w ≤ t)
    (l : p ≤ ρ w) : ¬ T.bad p x y := by
  intro bad
  obtain ⟨v, vw, k⟩ := ρ.lift _ _ l
  exact R.ok ((vw.trans ws).trans su) (R.mono (vw.trans ws) a)
    (R.mono (vw.trans wt) b) (T.keep k bad)

end BranchPiece

end BranchLemmas

/-! ### When does an embedding lift?

Let U be a measure on a set Z, for the cardinal ξ, and let π be a projection from F to P. An element
of j(P) is represented by a function on Z with values in P. The relation `mark k z r` says that r,
as the value of such a function at z, lies below the image of the condition k of F. As usual, only
almost every z matters.
-/

namespace Iterations
variable {ξ : Cardinal.{u}} {I Z F P Q : Type u} [Preorder F] [Preorder P] [Preorder Q]

/-- The embedding given by the measure U lifts to V^P, and the lifting exists in V^F. Intuitively,
then, F adds a generic filter for j(P) which contains the image of the generic filter for P. -/
structure EmbeddingLifts (U : Measure ξ Z) (π : Projection F P) where
  /-- The value r at z of an element of j(P) lies below the image of k. -/
  mark : F → Z → P → Prop
  /-- What lies below the image of k lies below the projection of k to P. So the generic filter for
  j(P) contains the image of the one for P. -/
  old : ∀ {k z r}, mark k z r → r ≤ π k
  lower : ∀ {k z r t}, t ≤ r → mark k z r → mark k z t
  /-- There is an element of j(P) below the image of k. -/
  possible : ∀ k, ∀ᶠ z in U, ∃ r, mark k z r
  /-- The image of an extension of k lies below the image of k. -/
  mono : ∀ {k k'}, k' ≤ k → ∀ᶠ z in U, ∀ r, mark k' z r → mark k z r
  /-- Genericity. If f represents an element of j(P) below the image of k, then some extension k' of
  k has its image below this element. -/
  split : ∀ k (f : Z → P), (∀ᶠ z in U, mark k z (f z)) →
    ∃ k' ≤ k, ∀ᶠ z in U, ∀ r, mark k' z r → r ≤ f z

/-- F is the product of A and B over M: a condition of F has coordinates in A and in B, given by a
and b, and the conditions of F are compared by means of them. The conditions of A and B have
coordinates in M, given by α and β, and x ∈ A and y ∈ B have a common extension in F if their
coordinates in M are compatible. (That both coordinates of a condition of F have the same coordinate
in M is not a part of the definition. Where we need it, it is a separate hypothesis.) -/
structure IsProductOver {F A B M : Type u} [Preorder F] [Preorder A] [Preorder B] [Preorder M]
    (α : A → M) (β : B → M) (a : F → A) (b : F → B) : Prop where
  le_iff : ∀ {f g}, f ≤ g ↔ a f ≤ a g ∧ b f ≤ b g
  glue : ∀ x y, ∀ c ≤ α x, c ≤ β y → ∃ f, a f ≤ x ∧ b f ≤ y

/-- The embedding lifts to V^P, and the lifting exists in the extension by the product P × Q. -/
abbrev LiftsWithFactor (U : Measure ξ Z) (P Q : Type u) [Preorder P] [Preorder Q] :=
  EmbeddingLifts U (Projection.fst P Q)

namespace EmbeddingLifts
variable {U : Measure ξ Z} {π : Projection F P} (L : EmbeddingLifts U π) (σ : Projection P Q)

/-- Let A be a property of the points z and of conditions of Q, where P projects to Q by σ. Say that
k forces A in the image if and only if, for almost every z, everything below the image of k has the
property A at z. This is to be read as "k forces A in the extension by j(Q)". -/
def ForcesInImage (k : F) (A : Z → Q → Prop) : Prop := ∀ᶠ z in U, ∀ r, L.mark k z r → A z (σ r)

variable {L σ} {k k' : F} {A : Z → Q → Prop}

/-- What k forces in the image is forced by every extension of k. -/
theorem ForcesInImage.down (h : L.ForcesInImage σ k A) (l : k' ≤ k) : L.ForcesInImage σ k' A := by
  filter_upwards [h, L.mono l] with z a b r m using a r (b r m)

/-- Two such statements can be combined. -/
theorem ForcesInImage.and {B : Z → Q → Prop} (h : L.ForcesInImage σ k A)
    (g : L.ForcesInImage σ k B) : L.ForcesInImage σ k fun z q ↦ A z q ∧ B z q := by
  filter_upwards [h, g] with z a b r m using ⟨a r m, b r m⟩

/-- What k forces in the image holds at some z for some condition below the projection of k. -/
theorem ForcesInImage.exists_point (h : L.ForcesInImage σ k A) : ∃ z, ∃ q ≤ σ (π k), A z q := by
  obtain ⟨z, a, r, m⟩ := (Filter.Eventually.and h (L.possible k)).exists
  exact ⟨z, σ r, σ.mono (L.old m), a r m⟩

/-- Let fewer than ξ properties be given, which are kept by extensions. If k forces in the image
that one of them can be reached, then some extension of k forces one of them. -/
theorem ForcesInImage.select (few : #I < ξ) {A : I → Z → Q → Prop}
    (mono : ∀ i z, ∀ {q s}, s ≤ q → A i z q → A i z s)
    (h : L.ForcesInImage σ k fun z q ↦ ∃ s ≤ q, ∃ i, A i z s) :
    ∃ k' ≤ k, ∃ i, L.ForcesInImage σ k' (A i) := by
  obtain ⟨i, e⟩ := U.select few (A := fun i z ↦ ∃ r, L.mark k z r ∧ A i z (σ r)) (by
    filter_upwards [h, L.possible k] with z a ⟨r, m⟩
    obtain ⟨s, l, i, b⟩ := a r m
    obtain ⟨t, u, v⟩ := σ.lift r s l
    exact ⟨i, t, L.lower u m, mono i z v b⟩)
  obtain ⟨f, hf⟩ := e.choice
  obtain ⟨k', l, g⟩ := L.split k f (hf.mono fun _ a ↦ a.1)
  exact ⟨k', l, i, by filter_upwards [hf, g] with z a b r m using mono i z (σ.mono (b r m)) a.2⟩

/-! ### Combinations of liftings

An embedding with critical point ξ does not move a partial ordering with fewer than ξ elements, and
so it lifts without any further forcing. If the embedding lifts to the extensions by several partial
orderings, then it lifts to the extension by their product. The same is true for the product of two
partial orderings over a small one, for instance for two names which are defined over the same small
partial ordering.
-/

variable (L) {F' P' : Type u} [Preorder F'] [Preorder P']

/-- The lifting still exists in a larger extension. -/
def above (ρ : Projection F' F) : EmbeddingLifts U (ρ.comp π) where
  mark k := L.mark (ρ k)
  old := L.old
  lower := L.lower
  possible k := L.possible (ρ k)
  mono l := L.mono (ρ.mono l)
  split k f h := by
    obtain ⟨k₁, l, h⟩ := L.split (ρ k) f h
    obtain ⟨k₂, l₂, e⟩ := ρ.lift k k₁ l
    exact ⟨k₂, l₂, by filter_upwards [h, L.mono e] with z a b r m using a r (b r m)⟩

/-- If the embedding lifts along π, then it also lifts along every projection σ which corresponds to
π under isomorphisms. -/
def congr {σ : Projection F' P'} (e : F' ≃o F) (d : P ≃o P') (same : ∀ x, d (π (e x)) = σ x) :
    EmbeddingLifts U σ where
  mark k z r := L.mark (e k) z (d.symm r)
  old h := by
    rw [← same]
    exact d.symm_apply_le.mp (L.old h)
  lower l := L.lower (d.symm.monotone l)
  possible k := (L.possible (e k)).mono fun _ ⟨r, m⟩ ↦ ⟨d r, by rwa [d.symm_apply_apply]⟩
  mono l := (L.mono (e.monotone l)).mono fun _ g r ↦ g _
  split k f h := by
    obtain ⟨s, l, g⟩ := L.split (e k) (fun z ↦ d.symm (f z)) h
    refine ⟨e.symm s, e.symm_apply_le.mpr l, g.mono fun z m r y ↦ d.symm.le_iff_le.mp (m _ ?_)⟩
    rwa [e.apply_symm_apply] at y

/-- The product of two liftings. -/
def prod {σ : Projection F' P'} (M : EmbeddingLifts U σ) : EmbeddingLifts U (π.prod σ) where
  mark k z r := L.mark k.1 z r.1 ∧ M.mark k.2 z r.2
  old h := ⟨L.old h.1, M.old h.2⟩
  lower l h := ⟨L.lower l.1 h.1, M.lower l.2 h.2⟩
  possible k := by
    filter_upwards [L.possible k.1, M.possible k.2] with z ⟨r, a⟩ ⟨s, b⟩ using ⟨(r, s), a, b⟩
  mono l := by
    filter_upwards [L.mono l.1, M.mono l.2] with z a b r m using ⟨a _ m.1, b _ m.2⟩
  split k f h := by
    obtain ⟨p, hp, a⟩ := L.split k.1 (fun z ↦ (f z).1) (h.mono fun _ a ↦ a.1)
    obtain ⟨q, hq, b⟩ := M.split k.2 (fun z ↦ (f z).2) (h.mono fun _ a ↦ a.2)
    exact ⟨(p, q), ⟨hp, hq⟩,
      by filter_upwards [a, b] with z a b r m using ⟨a _ m.1, b _ m.2⟩⟩

section
variable {M A B A' B' F F' : Type u} [Preorder M] [Preorder A] [Preorder B] [Preorder A']
    [Preorder B'] [Preorder F] [Preorder F']

/-- Let M have fewer than ξ elements, and suppose that the embedding lifts to the extensions by A
and by B, which both contain the extension by M. Then it lifts to the extension by the product of A
and B over M. The lifting exists in the extension by the product of A' and B' over M, if the
liftings for A and B exist in the extensions by A' and B'. -/
def productOver (few : #M < ξ) {π : Projection A' A} {σ : Projection B' B} (L : EmbeddingLifts U π)
    (R : EmbeddingLifts U σ) (α : Projection A M) (β : Projection B M) {a : F → A} {b : F → B}
    {a' : F' → A'} {b' : F' → B'} (E : IsProductOver α β a b)
    (E' : IsProductOver (π.comp α) (σ.comp β) a' b') (same : ∀ f, α (a f) = β (b f))
    {ρ : Projection F' F} (ha : ∀ f, a (ρ f) = π (a' f)) (hb : ∀ f, b (ρ f) = σ (b' f)) :
    EmbeddingLifts U ρ where
  mark f z r := L.mark (a' f) z (a r) ∧ R.mark (b' f) z (b r)
  old h := E.le_iff.mpr ⟨(ha _).symm ▸ L.old h.1, (hb _).symm ▸ R.old h.2⟩
  lower l h := ⟨L.lower (E.le_iff.mp l).1 h.1, R.lower (E.le_iff.mp l).2 h.2⟩
  possible f := by
    -- Since M has fewer than ξ elements, we may treat all m in M at the same time, for almost every
    -- z.
    have all := U.complete few (A := fun m z ↦ m ≤ α (π (a' f)) → ∃ r, L.mark (a' f) z r ∧ α r ≤ m)
      fun m ↦ by
        by_cases l : m ≤ α (π (a' f))
        · obtain ⟨x, hx, e⟩ := (π.comp α).lift _ m l
          filter_upwards [L.possible x, L.mono hx] with z ⟨r, h⟩ g _ using
            ⟨r, g r h, (α.mono (L.old h)).trans e⟩
        exact .of_forall fun _ h ↦ (l h).elim
    filter_upwards [R.possible (b' f), all] with z ⟨y, hy⟩ g
    obtain ⟨x, hx, l⟩ := g (β y) (by
      rw [← ha, same, hb]; exact β.mono (R.old hy))
    obtain ⟨r, h, k⟩ := E.glue x y _ le_rfl l
    exact ⟨r, L.lower h hx, R.lower k hy⟩
  mono l := by
    filter_upwards [L.mono (E'.le_iff.mp l).1, R.mono (E'.le_iff.mp l).2] with z g h r m using
      ⟨g _ m.1, h _ m.2⟩
  split k f good := by
    -- We first use the genericity of the first lifting, for the part of f z in A. It gives an
    -- extension x of a'(k).
    obtain ⟨x, hx, g₁⟩ := L.split (a' k) (fun z ↦ a (f z)) (good.mono fun _ h ↦ h.1)
    -- Claim. There is one condition m of M below the coordinate of x which, for almost every z,
    -- lies below the coordinate of f z. This is because the measure is ξ-complete and M has fewer
    -- than ξ elements.
    obtain ⟨m, g₂⟩ := U.select few (A := fun m z ↦ m ≤ α (π x) ∧ m ≤ β (b (f z))) (by
      filter_upwards [g₁, L.possible x] with z h ⟨r, e⟩
      exact ⟨α r, α.mono (L.old e), (α.mono (h r e)).trans_eq (same _)⟩)
    -- We extend the part in B of a given value in such a way that its coordinate lies below m, if
    -- this is possible. Then we use the genericity of the second lifting, and get an extension y.
    have ex (r : B) : ∃ t ≤ r, m ≤ β r → β t ≤ m := by
      by_cases e : m ≤ β r
      · exact (β.lift r m e).imp fun _ h ↦ ⟨h.1, fun _ ↦ h.2⟩
      exact ⟨r, le_rfl, fun h ↦ (e h).elim⟩
    choose low le in_m using ex
    obtain ⟨y, hy, g₃⟩ := R.split (b' k) (fun z ↦ low (b (f z)))
      (good.mono fun z h ↦ R.lower (le _) h.2)
    -- Some extension of the coordinate of y lies below the coordinate of x. To see this we look at
    -- a single point z.
    obtain ⟨z, ⟨h, r, e⟩, n, d⟩ := ((g₃.and (R.possible y)).and g₂).exists
    obtain ⟨k', h₁, h₂⟩ := E'.glue x y (β r) (((β.mono (h r e)).trans (in_m _ d)).trans n)
      (β.mono (R.old e))
    refine ⟨k', E'.le_iff.mpr ⟨h₁.trans hx, h₂.trans hy⟩, ?_⟩
    filter_upwards [g₁, g₃, L.mono h₁, R.mono h₂] with z b b' e e' r ⟨s, t⟩
    exact E.le_iff.mpr ⟨b _ (e _ s), (b' _ (e' _ t)).trans (le _)⟩

end

end EmbeddingLifts

namespace LiftsWithFactor
variable {U : Measure ξ Z} {K Q' : Type u} [Preorder K] [Preorder Q']

/-- The product of two liftings, where the additional forcings are multiplied, too. -/
def prod (L : LiftsWithFactor U P Q) (M : LiftsWithFactor U K Q') :
    LiftsWithFactor U (P × K) (Q × Q') :=
  (EmbeddingLifts.prod L M).congr {
    toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
    invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' :=
      ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h ↦ ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩ }
    (OrderIso.refl _) fun _ ↦ rfl

/-- The embedding does not move a partial ordering with fewer than ξ elements, and nothing has to be
added. -/
def small (U : Measure ξ Z) (few : #P < ξ) : LiftsWithFactor U P PUnit.{u+1} where
  mark k _ r := r ≤ k.1
  old h := h
  lower l h := l.trans h
  possible k := .of_forall fun _ ↦ ⟨k.1, le_rfl⟩
  mono l := .of_forall fun _ _ h ↦ h.trans l.1
  split k f h := by
    obtain ⟨p, e⟩ := U.const few f
    obtain ⟨_, a, b⟩ := (e.and h).exists
    exact ⟨(p, ⟨⟩), ⟨a ▸ b, le_rfl⟩, e.mono fun _ a _ m ↦ m.trans_eq a.symm⟩

/-- The full product of fewer than ξ liftings, where the additional forcings are multiplied, too. -/
def pi {P Q : I → Type u} [∀ i, Preorder (P i)] [∀ i, Preorder (Q i)] (few : #I < ξ)
    (L : ∀ i, LiftsWithFactor U (P i) (Q i)) : LiftsWithFactor U (∀ i, P i) (∀ i, Q i) where
  mark k z r := ∀ i, (L i).mark (k.1 i, k.2 i) z (r i)
  old h i := (L i).old (h i)
  lower l h i := (L i).lower (l i) (h i)
  possible k := (U.complete few fun i ↦ (L i).possible _).mono fun _ h ↦ Classical.skolem.mp h
  mono l := (U.complete few fun i ↦ (L i).mono ⟨l.1 i, l.2 i⟩).mono fun _ h _ m i ↦ h i _ (m i)
  split k f h := by
    choose p hp a using fun i ↦ (L i).split (k.1 i, k.2 i) (fun z ↦ f z i) (h.mono fun _ a ↦ a i)
    exact ⟨(fun i ↦ (p i).1, fun i ↦ (p i).2), ⟨fun i ↦ (hp i).1, fun i ↦ (hp i).2⟩,
      (U.complete few a).mono fun _ h _ m i ↦ h i _ (m i)⟩

/-- The additional forcing may be replaced by an isomorphic one. -/
def reorder (L : LiftsWithFactor U P Q) (e : Q' ≃o Q) : LiftsWithFactor U P Q' :=
  EmbeddingLifts.congr L ((OrderIso.refl P).prodCongr e) (OrderIso.refl P) fun _ ↦ rfl

end LiftsWithFactor

end Iterations

/-! ### From covers to a branch

Let fewer than d pieces of branches in V^F cover a system of height d which belongs to V^P, and
suppose that d is regular in V^F. Then one of the pieces is cofinal. Since the levels of the system
are small, we may even assume that all nodes of this piece have the same number on their levels. So
the piece is a cofinal branch in V^F for one of the relations. If disagreements are early for the
projection from F to P, then the branch lemma of Forcing/BranchLemmas gives a branch in V^P.
-/

namespace Iterations
open BranchLemmas

section
variable {τ μ d : Cardinal.{u}} {P F K J : Type u} [Preorder P] [Preorder F]

/-- A system with one relation, as a tree. -/
def tree (T : SystemName P μ d J) (j : J) : TreeName P (Idx μ) d where
  edge p := T.R p j
  mono := T.mono
  trans := T.trans
  compare l a b := (T.tree a b).2 l

/-- From covers to a branch. Let T be a P-name for a system of height d and width μ < d, let F
project to P such that disagreements are early, and let d be regular in V^F. If fewer than d pieces
of branches in V^F, each of them for one of the relations of T, meet all levels above n, then one of
the relations has a cofinal branch in V^P. -/
theorem exists_branch_of_covers {ϕ : Posets.Projection F P} (T : SystemName P μ d J)
    (early : DisagreementsAreEarly ϕ τ d) (one : 1 < τ) (safe : PosetPreservesRegular F d)
    (inf : ℵ₀ ≤ d) (lt : μ < d) (few : #K < d) {f : K → J} {u : F} {n : Idx d}
    (W : CoveringPieces (fun k ↦ ϕ.pull (T.incompatibleNodes (f k))) u n) :
    ∃ p ≤ ϕ u, ∃ j, Nonempty (SystemBranch T p j) := by
  have _ := Cardinal.noMaxOrder inf
  obtain ⟨r, hr, ⟨k, v⟩, high⟩ := exists_cofinal safe
    (prod_small inf few ((mk_ord_toType μ).trans_lt lt))
    (fun s x i ↦ (W.part x.1).read s (i, x.2)) (fun l h ↦ (W.part _).mono l h) fun s hs i ↦ by
      obtain ⟨i', hi⟩ := exists_gt (max n i)
      obtain ⟨t, ht, k, v, e⟩ := W.dense s hs i' ((le_max_left _ _).trans_lt hi)
      exact ⟨t, ht, (k, v), i', (le_max_right _ _).trans_lt hi, e⟩
  obtain ⟨p, hp, ⟨S⟩⟩ := TreeName.descend (T := tree T (f k)) (u := r) (x := v) (π := ϕ) {
    live := fun s i ↦ (W.part k).read s (i, v)
    mono := (W.part k).mono
    high := high
    edge := fun {s i l} hs il a b ↦ by
      have ok : ¬∀ q ≤ ϕ s, ∀ z, T.R q (f k) (i, v) z → ¬T.R q (f k) (l, v) z :=
        (W.part k).ok (hs.trans hr) a b
      push Not at ok
      obtain ⟨q, hq, z, e, g⟩ := ok
      obtain ⟨t, ht, m⟩ := ϕ.lift s q hq
      exact ⟨t, ht, T.mono m ((T.tree e g).2 il)⟩ } early one
  refine ⟨p, hp.trans (ϕ.mono hr), f k, ⟨fun q x ↦ q ≤ p ∧ x.2 = v ∧ S.live q x.1,
    fun l h ↦ ⟨l.trans h.1, h.2.1, S.mono l h.2.2⟩, fun q hq i ↦ ?_, ?_⟩⟩
  · obtain ⟨s, hs, l, il, e⟩ := S.high q hq i
    exact ⟨s, hs, (l, v), il, hs.trans hq, rfl, e⟩
  rintro q ⟨i, _⟩ ⟨l, _⟩ ⟨hq, rfl, a⟩ ⟨_, rfl, b⟩
  obtain ⟨s, hs, m, h, e⟩ := S.high q hq (max i l)
  obtain ⟨t, ht, x⟩ := S.edge (hs.trans hq) ((le_max_left _ _).trans_lt h) (S.mono hs a) e
  obtain ⟨t', ht', y⟩ := S.edge ((ht.trans hs).trans hq) ((le_max_right _ _).trans_lt h)
    (S.mono (ht.trans hs) b) (S.mono ht e)
  exact ⟨t', (ht'.trans ht).trans hs, _, T.mono ht' x, y⟩

end

end Iterations

/-! ### The tree property for systems

We follow the argument for trees which was sketched at the beginning. Let a function h from Z to ξ
be given which represents the ordinal ξ, or some ordinal between ξ and j(ξ). Fix a node of the image
of the system on this level. For each relation of the system the nodes which lie below it form a
piece of a branch, and these pieces together meet every level below ξ. If every cover in V^F gives a
branch in V^P, then we are done. In fact we consider not only P but every partial ordering Q to
which P projects.
-/

namespace Iterations.EmbeddingLifts
open BranchLemmas
variable {τ ξ : Cardinal.{u}} {I Z F P Q : Type u} [Preorder F] [Preorder P] [Preorder Q]
    {U : Measure ξ Z} {ρ : Projection F P} (L : EmbeddingLifts U ρ) (σ : Projection P Q)
    {h : Z → Idx ξ} (above : ∀ i, ∀ᶠ z in U, i < h z)

section
include L above

/-- Let ξ be infinite, and let a system of height ξ and width τ < ξ with fewer than ξ relations be
given in V^Q. Let k be a condition of F whose projection extends the root. Then k has an extension q
such that there are pieces of branches in V^F, below q, for the relations of the system, which
together meet every level above a given one. -/
theorem exists_coveringPieces (A : SystemName Q τ ξ I) (inf : ℵ₀ ≤ ξ) (ht : τ < ξ) (few : #I < ξ)
    {k : F} (hk : σ (ρ k) ≤ A.root) (n : Idx ξ) : ∃ q ≤ k,
      Nonempty (CoveringPieces (fun j ↦ (ρ.comp σ).pull (A.incompatibleNodes j)) q n) := by
  have size := (mk_ord_toType _).trans_lt ht
  -- We fix the number x of a node on the level h(z).
  obtain ⟨q, hq, x, hx⟩ := ForcesInImage.select (L := L) (σ := σ) (k := k)
    (A := fun (x : Idx τ) z r ↦ A.present r (h z, x)) size (fun _ _ _ _ t ↦ A.keep t)
    (.of_forall fun z r m ↦ A.level (σ r) ((σ.mono (L.old m)).trans hk) (h z))
  -- The piece for the relation j consists of the nodes which lie below the fixed node with respect
  -- to j.
  let part (j : I) : BranchPiece ((ρ.comp σ).pull (A.incompatibleNodes j)) q := {
    read v w := L.ForcesInImage σ v fun z r ↦ A.R r j w (h z, x)
    mono := fun l t ↦ t.down l
    ok := by
      rintro v y w _ t d bad
      obtain ⟨z, r, l, m, n⟩ := (t.and d).exists_point
      exact bad r l (h z, x) m n }
  refine ⟨q, hq, ⟨part, fun v e i _ ↦ ?_⟩⟩
  -- On every level i some node lies below the fixed one with respect to some relation. There are
  -- fewer than ξ possibilities, so one of them can be decided.
  obtain ⟨r, g, ⟨j, y⟩, u⟩ := ForcesInImage.select (L := L) (σ := σ) (k := v)
    (A := fun (y : I × Idx τ) z r ↦ A.R r y.1 (i, y.2) (h z, x)) (prod_small inf few size)
    (fun _ _ _ _ m ↦ A.mono m) (by
      filter_upwards [above i, hx.down e] with z l b r m
      obtain ⟨w, l, k, y, a⟩ := A.pred l (b r m)
      exact ⟨w, l, (k, y), a⟩)
  exact ⟨r, g, j, y, u⟩

/-- The tree property for systems, if covers by pieces of branches in V^F give branches in V^Q. -/
theorem treeProperty (dense : (ρ.comp σ).HasDenseImage) (inf : ℵ₀ ≤ ξ) (ht : τ < ξ)
    (back : ∀ J : Type u, #J < τ → ∀ (T : SystemName Q τ ξ J) u n,
      CoveringPieces (fun j ↦ (ρ.comp σ).pull (T.incompatibleNodes j)) u n →
      ∃ p ≤ σ (ρ u), ∃ j, Nonempty (SystemBranch T p j)) :
    TreePropertyForSystems Q τ ξ := by
  intro J few T
  obtain ⟨k, l⟩ := dense T.root
  obtain ⟨n⟩ : Nonempty (Idx ξ) :=
    mk_ne_zero_iff.mp (by rw [mk_ord_toType]; exact (aleph0_pos.trans_le inf).ne')
  obtain ⟨q, m, ⟨c⟩⟩ := L.exists_coveringPieces σ above T inf ht (few.trans ht) l n
  obtain ⟨v, vq, b⟩ := back J few T q n c
  exact ⟨v, vq.trans (((ρ.comp σ).mono m).trans l), b⟩

end

/-! ### Coherent choices: the relations at ξ

We turn to the second principle. Let fewer than τ relations <_x on the ordinals below ξ be given in
V^Q, each of them tree-like: if i and j lie below a common ordinal with respect to <_x, and i < j,
then i <_x j. Coherent choices consist of a set L_i of relations for every i above some n. The set
L_i is supposed to be large, in the sense that it contains all x which satisfy finitely many
statements k <_x l, and the choices are supposed to be coherent: if i < j and x belongs to both L_i
and L_j, then i <_x j.

The natural choice is to put x into L_i if i <_x η, where η is the ordinal which is represented by
h. Then coherence is immediate, because <_x is tree-like. And L_i is large: this is the lemma
`enough`. But this choice lives in V^F, and we have to find one in V^Q. This is the subject of the
next section.
-/

variable (h) (A : TreelikeRelations Q I ξ)

/-- The condition p forces that i lies below the ordinal h with respect to <_x. -/
def Reaches (p : F) (i : Idx ξ) (x : I) :=
  L.ForcesInImage σ p fun z r ↦ i < h z ∧ A.edge r x i (h z)

variable {L σ h A}

/-- If u forces that both i and j lie below the ordinal h with respect to <_x, and i < j, then i <_x
j is forced by the projection of u to Q. -/
theorem Reaches.edge {u : F} {i j x} (ij : i < j) (e : L.Reaches σ h A u i x)
    (g : L.Reaches σ h A u j x) : A.edge (σ (ρ u)) x i j := by
  apply A.closed
  intro p l
  obtain ⟨v, vu, k⟩ := (ρ.comp σ).lift u _ l
  obtain ⟨z, w, o, ⟨_, t⟩, jz, b⟩ := ((e.down vu).and (g.down vu)).exists_point
  exact ⟨w, o.trans k, A.tree ij jz t b⟩

variable (L σ h A)

/-- Some extension v of u which lies above p forces that both n and i lie below the ordinal h with
respect to <_x. -/
def PossibleAt (u : F) (n i : Idx ξ) (p : Q) (x : I) :=
  ∃ v ≤ u, p ≤ σ (ρ v) ∧ L.Reaches σ h A v n x ∧ L.Reaches σ h A v i x

variable {L σ h A}

/-- This is preserved by extensions of p. -/
theorem PossibleAt.down {u : F} {n i : Idx ξ} {p q : Q} {x : I} (e : L.PossibleAt σ h A u n i p x)
    (l : q ≤ p) : L.PossibleAt σ h A u n i q x := by
  obtain ⟨v, k, o, g, j⟩ := e
  exact ⟨v, k, l.trans o, g, j⟩

variable (L A)

include above in
/-- Let fewer than ξ relations be given, and let n < i. Below every condition of Q which lies below
the projection of u there are an extension r and finitely many statements k <_x l with the following
property: if a condition t ≤ r forces these statements for x, then x satisfies `PossibleAt u n i` at
some extension of t. -/
theorem enough (few : #I < ξ) {u : F} {n i : Idx ξ} (l : n < i) {q : Q} (low : q ≤ σ (ρ u)) :
    ∃ r ≤ q, ∃ s, TreelikeRelations.Increasing s ∧
      ∀ t ≤ r, ∀ x, A.ForcesPairs s t x → ∃ w ≤ t, L.PossibleAt σ h A u n i w x := by
  -- Towards a contradiction, suppose that finitely many statements never suffice. Then for every k
  -- above i we find some x with n <_x k and i <_x k for which it is impossible that n and i lie
  -- below the ordinal h.
  by_contra no
  let B (p : Q) (x : I) := ∀ w ≤ p, ¬ L.PossibleAt σ h A u n i w x
  have dense (p : Q) (pq : p ≤ q) (k : Idx ξ) (ik : i < k) :
      ∃ w ≤ p, ∃ x, A.edge w x n k ∧ A.edge w x i k ∧ B w x := by
    by_contra! ban
    have nk := l.trans ik
    refine no ⟨p, pq, {(n, k), (i, k)}, ?_, ?_⟩
    · intro z m
      simp only [Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with rfl|rfl
      · exact nk
      exact ik
    intro t tp x h
    by_contra! g
    exact ban t tp x (h (n, k) (by simp)) (h (i, k) (by simp)) g
  obtain ⟨v, vu, w⟩ := (ρ.comp σ).lift u _ low
  -- We apply this to the ordinal h. This gives one x such that n and i lie below h with respect to
  -- <_x, although this has been excluded for x.
  obtain ⟨r, rv, x, e⟩ := ForcesInImage.select (L := L) (σ := σ) (k := v)
    (A := fun x z p ↦ i < h z ∧ A.edge p x n (h z) ∧ A.edge p x i (h z) ∧ B p x) few
    (fun _ _ _ _ m ⟨b, e, k, g⟩ ↦ ⟨b, A.mono m e, A.mono m k, fun s h ↦ g s (h.trans m)⟩) (by
      filter_upwards [above i] with z lt r m
      obtain ⟨t, k, x, d⟩ := dense (σ r) ((σ.mono (L.old m)).trans w) _ lt
      exact ⟨t, k, x, lt, d⟩)
  obtain ⟨z, p, hp, _, _, _, ban⟩ := e.exists_point
  exact ban p le_rfl ⟨r, rv.trans vu, hp, e.mono fun _ g r m ↦ ⟨l.trans (g r m).1, (g r m).2.1⟩,
    e.mono fun _ g r m ↦ ⟨(g r m).1, (g r m).2.2.1⟩⟩

/-! ### Coherent choices in V^Q

Now we compare two conditions of F over the same condition of Q. One of them may force i <_x η and
the other one j <_x η, where i < j and i <_x j fails in V^Q. We call this a dispute about x. The
hypothesis `SquareKeepsCofinality` says that below some pair v every dispute about x occurs already
below some fixed n < ξ. We put x into L_i if both members of the pair v can still force that n and i
lie below η with respect to <_x. Since n itself is there, there can be no dispute about x below n,
and hence no dispute at all.
-/

include L above in
/-- Suppose that τ ≤ ξ and that `SquareKeepsCofinality` holds for the projection from F to Q at
(τ,ξ). Then V^Q has coherent choices at (τ,ξ). -/
theorem coherentChoices (dense : (ρ.comp σ).HasDenseImage) (lt : τ ≤ ξ)
    (pair : SquareKeepsCofinality (ρ.comp σ) τ ξ) : CoherentChoicesAt Q τ ξ := by
  intro I few A p
  obtain ⟨u, up⟩ := dense p
  -- A dispute about x at j: for some i < j the first member of the pair forces i <_x η, the second
  -- one forces j <_x η, but i <_x j is not forced by any extension of their common condition in Q.
  let Dispute (t : PairsOver (ρ.comp σ)) (x : I) (j : Idx ξ) :=
    ∃ i, i < j ∧ (∀ p ≤ t.val.1, ¬ A.edge p x i j) ∧
      L.Reaches σ h A t.val.2.1 i x ∧ L.Reaches σ h A t.val.2.2 j x
  -- We take a pair v and a bound n for all disputes. For i > n let L_i consist of the x such that
  -- both members of v can still force n <_x η and i <_x η.
  obtain ⟨v, vu, n, k⟩ := pair I few Dispute (by
      rintro t s x j l ⟨i, ij, b, u, v⟩
      exact ⟨i, ij, fun p k ↦ b p (k.trans l.1), u.down l.2.1, v.down l.2.2⟩)
    ⟨(σ (ρ u), u, u), le_rfl, le_rfl⟩
  let live (q : Q) (i : Idx ξ) (x : I) :=
    L.PossibleAt σ h A v.val.2.1 n i q x ∧ L.PossibleAt σ h A v.val.2.2 n i q x
  refine ⟨v.val.1, vu.1.trans up, ⟨n, live, ?_, ?_, ?_⟩⟩
  · exact fun l e ↦ ⟨e.1.down l, e.2.down l⟩
  -- Claim. L_i is large. We apply `enough` to both members of the pair, one after the other.
  · intro q qv i l
    have j := few.trans_le lt
    obtain ⟨r, rq, s, hs, A'⟩ := L.enough above A j l (qv.trans v.property.1)
    obtain ⟨w, wr, t, ht, D'⟩ := L.enough above A j l (rq.trans (qv.trans v.property.2))
    refine ⟨w, wr.trans rq, s ∪ t, ?_, ?_⟩
    · intro z g
      exact (Finset.mem_union.mp g).elim (hs z) (ht z)
    intro o ow x accept
    obtain ⟨y, yo, z⟩ := A' o (ow.trans wr) x (fun e l ↦ accept e (Finset.mem_union_left _ l))
    obtain ⟨b, by', m⟩ :=
      D' y (yo.trans ow) x (fun e l ↦ A.mono yo (accept e (Finset.mem_union_right _ l)))
    exact ⟨b, by'.trans yo, z.down by', m⟩
  -- Claim. The choices are coherent. If i <_x j failed for some i < j and some x in both sets,
  -- then we would have a dispute about x, hence also one about ordinals g < d below n. But n lies
  -- below η for both members of the pair. So g <_x n and d <_x n, and therefore g <_x d, a
  -- contradiction.
  rintro q i j x qv _ ij ⟨⟨s, vs, qs, ns, si⟩, _⟩ ⟨_, t, vt, qt, nt, tj⟩
  by_contra bad
  obtain ⟨r, rq, ban⟩ := A.absent bad
  let m : PairsOver (ρ.comp σ) := ⟨(r, s, t), rq.trans qs, rq.trans qt⟩
  obtain ⟨w, wm, d, dn, g, dg, ng, e, f⟩ := k m ⟨rq.trans qv, vs, vt⟩ x j ⟨i, ij, ban, si, tj⟩
  have left := A.mono w.property.1 (e.edge (dg.trans dn) (ns.down wm.2.1))
  have right := A.mono w.property.2 (f.edge dn (nt.down wm.2.2))
  exact ng _ le_rfl (A.tree dg dn left right)

end Iterations.EmbeddingLifts

end TreeProperty
