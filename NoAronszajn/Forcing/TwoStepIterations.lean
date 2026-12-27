module

public import NoAronszajn.Forcing.NamesAndQuotients

/-!
# Two-step iterations, term forcing, and directed closure

Let C be a partial ordering, and let Q̇ be a C-name for a partial ordering. We want to handle the
two-step iteration C ∗ Q̇, but we do not want to work with names for arbitrary sets. What do we have
to know about Q̇? In this proof the elements of Q̇ can always be represented by the elements of a
ground model set X. Then only the ordering depends on the generic filter, and everything is
contained in the relation "c forces x ≤ y" between conditions c ∈ C and elements x and y of X. This
is an `Iterations.PosetName C X`. All names for partial orderings will have this form.

**The idea.** Such a name gives rise to two partial orderings in the ground model. One is the
two-step iteration, whose conditions are the pairs (c, x) (`Iterations.PosetName.TwoStep`). The
other one is the term forcing: this is the set X, where x ≤ y means that every condition of C forces
x ≤ y (`Iterations.PosetName.TermForcing`). The idea goes back to Laver. The product of C with the
term forcing projects to the iteration, and the term forcing is as closed as Q̇ is forced to be. So
we may often replace an iteration by a product, and products can be reordered and factored at will.

The main notion of the chapter is directed closure. What does it mean that Q̇ is forced to be
<κ-directed closed? Our definition is `Iterations.PosetName.IsDirectedClosed κ`. Let fewer than κ
elements f i of X be given in the ground model, together with a name for a set of indices. Suppose
it is forced that the elements f i with these indices form a directed set. Then there is one w ∈ X
which is forced to lie below all of them. We remark that the family f and the lower bound w belong
to the ground model, and only the set of indices is a name. One would like to allow that the f i are
names as well. This is a question which has to be answered separately; see
`Posets.exists_bound_of_names` in Forcing/FullSupportIterations.

The advantage of this property is that it passes to everything which we build. It passes to an
initial part of the partial ordering over which the name is given, and, for a regular κ, to products
with supports of size less than κ (`Iterations.PosetName.supportProd_directedClosed`). The elements
of such a product are partial functions with fewer than κ entries. Cohen forcings and collapses in
V^C will be of this kind. Their conditions are partial functions whose values are C-names, and c
forces that x extends y if x is defined wherever y is and if c forces that the values are equal
there. So we need the passage from T to names for elements of T (`Iterations.PosetName.onNames`),
and names T which are symmetric, that is, names for equivalence relations.

The result is a calculus for iterations. The two parts of the Mitchell-type forcings, the stages of
the lottery preparation, and whatever comes later in an iteration will all be given in this form.

## Main definitions

* `Iterations.PosetName`: a name for a partial ordering of a ground model set.
* `Iterations.PosetName.TwoStep` and `Iterations.PosetName.TermForcing`: the two-step iteration, and
  the term forcing.
* `Iterations.PosetName.IsDirectedClosed`: the name is forced to be <κ-directed closed.
* `Iterations.PosetName.IsSymmetric`: the name is a name for an equivalence relation.
* `Iterations.InitialPart`: C is an initial part of P, as the first factor of an iteration.
* `Iterations.PosetName.pull` and `Iterations.PosetName.prodName`: a name which is read over a
  larger partial ordering, and the product of two names.
* `SmallSupport`: partial functions with fewer than κ entries.
* `Iterations.PosetName.onNames` and `Iterations.PosetName.supportProd`: the passage to names for
  elements, and products with supports of size less than κ.

## Main results

* `Iterations.PosetName.IsDirectedClosed.fixed`: the term forcing is <κ-directed closed if this is
  forced for the name.
* `Iterations.PosetName.supportProd_directedClosed`: for a regular κ directed closure passes to
  products with small support.
-/

@[expose] public section

open Cardinal Set TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty

/-! ### Directed closure

A partial ordering is <d-directed closed if every directed set of fewer than d conditions has a
lower bound. In particular it is then <d-closed.
-/

namespace BV
variable {H : Type u} [Preorder H] {d : Cardinal.{u}}

/-- Say that the partial ordering H is <d-directed closed if and only if every nonempty directed
family of fewer than d conditions has a lower bound. -/
def DirectedClosed (d : Cardinal.{u}) (H : Type u) [Preorder H] :=
  ∀ (I : Type u) [Nonempty I], #I < d → ∀ f : I → H, Directed (· ≥ ·) f → ∃ p, ∀ i, p ≤ f i

/-- A <d-directed closed partial ordering is <d-closed. -/
theorem closed_of_directed (h : DirectedClosed d H) : IsLtClosed d H := by
  apply isLtClosed_iff.mpr
  intro J _ _ _ small f ant
  exact h J small f fun i j ↦ ⟨max i j, ant (le_max_left _ _), ant (le_max_right _ _)⟩

end BV

/-! ### Functions with small supports

`SmallSupport κ A` is the set of all partial functions x with fewer than κ entries whose value x(i)
belongs to A i. In the ground model these functions are ordered by extension; this is the partial
ordering `LtPartialFunction` of the library Tau Ceti. Names will compare them in other ways, too. We
need a few facts about values and supports.
-/

section
open TauCeti.Forcing.LtPartialFunction
variable {κ : Cardinal.{u}} {I : Type u} {A : I → Type u}

/-- The set of all partial functions with fewer than κ entries whose value at i belongs to A i. In
the ground model it is ordered by extension. -/
abbrev SmallSupport (κ : Cardinal.{u}) {I : Type u} (A : I → Type u) := LtPartialFunction κ A

namespace SmallSupport

/-- The function without entries. -/
def empty (κ : Cardinal.{u}) (pos : 0 < κ) (A : I → Type u) : SmallSupport κ A :=
  ⟨fun _ ↦ none, by simpa⟩

/-- The value at an argument in the support. -/
def atPoint (p : SmallSupport κ A) (i : I) (h : i ∈ p.dom) : A i :=
  (p.lookup i).get (mem_dom.mp h)

/-- The function p has this value. -/
theorem get (p : SmallSupport κ A) (i : I) (h : i ∈ p.dom) : p.lookup i = some (p.atPoint i h) :=
  (Option.some_get (mem_dom.mp h)).symm

/-- The function with a given small support S and given values. -/
def pack (S : Set I) (size : #S < κ) (f : ∀ i : S, A i.val) : SmallSupport κ A :=
  ⟨fun i ↦ if h : i ∈ S then some (f ⟨i, h⟩) else none, by
    refine (mk_le_mk_of_subset ?_).trans_lt size
    intro i hi
    by_contra n
    simp [n] at hi⟩

/-- It has the prescribed values on S. -/
theorem packed {S : Set I} {size : #S < κ} {f : ∀ i : S, A i.val} {i : I} (h : i ∈ S) :
    (pack S size f).lookup i = some (f ⟨i, h⟩) := dite_eq_left h

end SmallSupport

end

/-! ### Names for partial orderings

We read `T.le c x y` as "c forces x ≤ y". A name for a set of indices is given by a relation A i p,
which we read as "p forces that i belongs to the set"; we also say that f i is requested at p.
`ForcesDirected` says that the requested elements are forced to be directed, and
`IsDirectedClosed κ` gives a lower bound if there are fewer than κ indices.
-/

namespace Iterations
open Posets
open BV (DirectedClosed)
variable {κ : Cardinal.{u}} {C X I : Type u} [Preorder C]

/-- A C-name for a partial ordering of the ground model set X. We read le c x y as "c forces x ≤ y".
-/
structure PosetName (C X : Type u) [Preorder C] where
  le : C → X → X → Prop
  refl : ∀ c x, le c x x
  trans : ∀ {c x y z}, le c x y → le c y z → le c x z
  mono : ∀ {c r x y}, r ≤ c → le c x y → le r x y
  /-- What holds densely below c holds at c. -/
  dense : ∀ {c x y}, (∀ r ≤ c, ∃ t ≤ r, le t x y) → le c x y

/-- Each of the properties R i is kept by extensions. -/
def KeptByExtensions (R : I → C → Prop) := ∀ i, ∀ {p q}, q ≤ p → R i p → R i q

namespace PosetName
variable (T : PosetName C X)

/-- The condition p forces that x and y are equivalent. -/
def ForcesEquiv (p : C) (x y : X) := T.le p x y ∧ T.le p y x

/-- Say that T is *symmetric* if and only if a condition which forces x ≤ y also forces y ≤ x. So T
is a name for an equivalence relation. -/
def IsSymmetric : Prop := ∀ ⦃c x y⦄, T.le c x y → T.le c y x

/-- Every condition forces x ≤ y. -/
def ForcedByAll (x y : X) := ∀ p, T.le p x y

/-- Equal conditions force the same. -/
theorem le_congr {c c' : C} {x y : X} (h : c = c') : T.le c x y ↔ T.le c' x y := h ▸ Iff.rfl

/-- Equal elements are comparable. -/
theorem le_of_eq {c : C} {x y : X} (h : x = y) : T.le c x y := h ▸ T.refl _ _

/-- We read A i p as "p forces that i belongs to the index set", and say that f i is requested at p.
The requested elements are forced to be directed: if f i and f j are requested at p, then some
extension of p requests an element which it forces to lie below both of them. -/
def ForcesDirected (f : I → X) (A : I → C → Prop) :=
  ∀ p i j, A i p → A j p → ∃ q ≤ p, ∃ k, A k q ∧ T.le q (f k) (f i) ∧ T.le q (f k) (f j)

/-- Say that the name T is forced to be <κ-directed closed if and only if the following holds. Let
fewer than κ elements f i of X be given, and a name A for a set of indices, such that the elements
requested by A are forced to be directed. Then there is one w ∈ X such that p forces w ≤ f i
whenever p requests f i. Note that the family f and the lower bound w belong to the ground model. -/
def IsDirectedClosed (κ : Cardinal.{u}) :=
  ∀ (I : Type u), #I < κ → ∀ (f : I → X) (A : I → C → Prop), KeptByExtensions A →
    T.ForcesDirected f A → ∃ w, ∀ i p, A i p → T.le p w (f i)

/-- The two-step iteration C ∗ T. Its conditions are pairs of a condition of C and an element of X.
-/
def TwoStep (_T : PosetName C X) := C × X

/-- The ordering of the two-step iteration: (c, x) extends (d, y) if c extends d and forces x ≤ y.
-/
instance : Preorder T.TwoStep where
  le f g := f.1 ≤ g.1 ∧ T.le f.1 f.2 g.2
  le_refl f := ⟨le_rfl, T.refl _ _⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1, T.trans a.2 (T.mono a.1 b.2)⟩

/-- The pair of c and x, as a condition of the iteration. -/
abbrev condition (c : C) (x : X) : T.TwoStep := (c, x)

/-- The projection of the iteration to its first factor. -/
def fst : Projection T.TwoStep C where
  toFun p := p.1
  mono _ _ l := l.1
  lift f p h := ⟨(p, f.2), ⟨h, T.refl _ _⟩, le_rfl⟩

/-- The term forcing for T: the set X, where x ≤ y means that this is forced by every condition of
C. -/
structure TermForcing (T : PosetName C X) where
  val : X

/-- The ordering of the term forcing: x ≤ y if every condition forces this. -/
instance : Preorder T.TermForcing where
  le x y := T.ForcedByAll x.val y.val
  le_refl _ p := T.refl p _
  le_trans _ _ _ h k p := T.trans (h p) (k p)

variable {T}

/-- If the name T is forced to be <κ-directed closed, then its term forcing is <κ-directed closed.
-/
theorem IsDirectedClosed.fixed (h : T.IsDirectedClosed κ) : DirectedClosed κ T.TermForcing := by
  intro I _ small f dir
  have act : T.ForcesDirected (fun i ↦ (f i).val) (fun _ _ ↦ True) := by
    intro p i j _ _
    obtain ⟨k, l, r⟩ := dir i j
    exact ⟨p, le_rfl, k, trivial, l p, r p⟩
  obtain ⟨w, hw⟩ := h I small _ _ (fun _ _ _ _ e ↦ e) act
  exact ⟨⟨w⟩, fun i p ↦ hw i p trivial⟩

end PosetName

end Iterations

/-! ### Products of names for partial orderings

We form the product of a family of C-names for partial orderings, with supports of size less than κ.
Lower bounds are taken coordinate by coordinate, and for a regular κ the union of fewer than κ
supports is again small.
-/

namespace Iterations
open TauCeti.Forcing.LtPartialFunction
variable {b κ : Cardinal.{u}} {C I : Type u} [Preorder C]
variable {A : I → Type u}

namespace PosetName

/-- The product, with supports of size less than κ, of a family of C-names for partial orderings. A
condition forces x ≤ y if x is defined wherever y is, and if it forces the inequality at each of
these coordinates. -/
def supportProd (κ : Cardinal.{u}) (T : ∀ i, PosetName C (A i)) :
    PosetName C (SmallSupport κ A) where
  le p x y := ∀ i b, y.lookup i = some b → ∃ z, x.lookup i = some z ∧ (T i).le p z b
  refl p x i b h := ⟨b, h, (T i).refl _ _⟩
  trans := by
    intro c x y z h k i b e
    obtain ⟨w, hw, g⟩ := k i b e
    obtain ⟨t, ht, f⟩ := h i w hw
    exact ⟨t, ht, (T i).trans f g⟩
  mono := by
    intro c v x y l h i b e
    obtain ⟨t, ht, g⟩ := h i b e
    exact ⟨t, ht, (T i).mono l g⟩
  dense := by
    intro c x y h i b e
    obtain ⟨_, _, l⟩ := h c le_rfl
    obtain ⟨t, ht, _⟩ := l i b e
    refine ⟨t, ht, (T i).dense ?_⟩
    intro v hv
    obtain ⟨w, hw, k⟩ := h v hv
    obtain ⟨s, hs, g⟩ := k i b e
    exact ⟨w, hw, (Option.some.inj (hs.symm.trans ht)) ▸ g⟩

variable {T : ∀ i, PosetName C (A i)} {x y : SmallSupport κ A} {c : C}

/-- An inequality between functions can be read at each coordinate. -/
theorem supportProd_le_at (e : (supportProd κ T).le c x y) {i : I} {b t}
    (by' : y.lookup i = some b) (tx : x.lookup i = some t) : (T i).le c t b := by
  obtain ⟨u, g, h⟩ := e i b by'
  exact Option.some.inj (g.symm.trans tx) ▸ h

/-- The function with empty support is the largest element. -/
theorem supportProd_le_empty (T : ∀ i, PosetName C (A i)) (pos : 0 < κ) (c x) :
    (supportProd κ T).le c x (SmallSupport.empty κ pos A) := fun _ _ h ↦ by cases h

/-- If x ≤ y is forced, then the support of y is contained in the support of x. -/
theorem supportProd_dom (e : (supportProd κ T).le c x y) : y.dom ⊆ x.dom := by
  intro i hi
  obtain ⟨b, hb⟩ := mem_dom_iff_exists.mp hi
  obtain ⟨z, hz, _⟩ := e i b hb
  exact mem_dom_iff_exists.mpr ⟨z, hz⟩

/-- For a regular κ, directed closure passes from the factors to the product with supports of size
less than κ. -/
theorem supportProd_directedClosed (reg : κ.IsRegular) (h : ∀ i, (T i).IsDirectedClosed κ) :
    (supportProd κ T).IsDirectedClosed κ := by
  intro J size f U mono dir
  -- The support of the lower bound is the union of all supports.
  let S := ⋃ j, (f j).dom
  have few : #S < κ :=
    (card_iUnion_lt_iff_forall_of_isRegular reg size).mpr (fun j ↦ (f j).mk_dom_lt)
  -- At a coordinate i we consider those requested functions which are defined there. Their values
  -- are directed, since an extension of a function has a larger support. So they have a lower
  -- bound.
  have point (i : S) : ∃ z : A i.val, ∀ j p, U j p → ∀ u, (f j).lookup i.val = some u →
      (T i.val).le p z u := by
    let K := {j : J // i.val ∈ (f j).dom}
    let g (k : K) := (f k.val).atPoint i.val k.property
    let R (k : K) := U k.val
    have active : (T i.val).ForcesDirected g R := by
      intro p k l hk hl
      obtain ⟨q, hq, j, hj, s, t⟩ := dir p k.val l.val hk hl
      let y : K := ⟨j, supportProd_dom s k.property⟩
      have r := (f j).get i.val y.property
      exact ⟨q, hq, y, hj, supportProd_le_at s ((f k.val).get _ _) r,
        supportProd_le_at t ((f l.val).get _ _) r⟩
    obtain ⟨z, hz⟩ := h i.val K ((mk_subtype_le _).trans_lt size) g R (fun k ↦ mono k.val) active
    refine ⟨z, ?_⟩
    intro j p a u hu
    let k : K := ⟨j, mem_dom_iff_exists.mpr ⟨u, hu⟩⟩
    have eq : g k = u := Option.some.inj (((f j).get _ k.property).symm.trans hu)
    exact eq ▸ hz k p a
  choose z hz using point
  refine ⟨SmallSupport.pack S few z, ?_⟩
  intro j p a i v e
  have t : i ∈ S := mem_iUnion.mpr ⟨j, mem_dom_iff_exists.mpr ⟨v, e⟩⟩
  exact ⟨z ⟨i, t⟩, SmallSupport.packed t, hz ⟨i, t⟩ j p a v e⟩

end PosetName

end Iterations

/-! ### Initial parts of a partial ordering

`InitialPart C P` says that C is an initial part of P, as the first factor of an iteration: `take`
restricts a condition of P to C, and `put` extends a condition of C trivially. A C-name for a
partial ordering can be read over P (`pull`). Conversely a P-name gives a C-name, in which a
condition of C forces what its trivial extension forces (`initial`).
-/

namespace Iterations
open Posets
variable {κ : Cardinal.{u}} {C P X : Type u} [Preorder C] [Preorder P]

/-- The partial ordering C is an initial part of P, as the first factor of an iteration. `take`
restricts a condition of P to C, and `put` extends a condition of C trivially. -/
structure InitialPart (C P : Type u) [Preorder C] [Preorder P] where
  take : Projection P C
  put : C → P
  mono : Monotone put
  /-- The restriction of the trivial extension of c is c. -/
  read : ∀ c, take (put c) = c
  /-- A condition extends the trivial extension of its restriction. -/
  above : ∀ p, p ≤ put (take p)

namespace InitialPart
variable (e : InitialPart C P)

/-- The projection to an initial part has a dense image. -/
theorem onto : e.take.HasDenseImage := fun c ↦ ⟨e.put c, (e.read c).le⟩

/-- A condition extends `put c` if and only if its restriction extends c. -/
theorem iff {p : P} {c : C} : p ≤ e.put c ↔ e.take p ≤ c :=
  ⟨fun l ↦ (e.take.mono l).trans_eq (e.read c), fun l ↦ (e.above p).trans (e.mono l)⟩

/-- If C has a largest condition, then so does P. -/
abbrev orderTop [OrderTop C] : OrderTop P where
  top := e.put ⊤
  le_top p := (e.above p).trans (e.mono le_top)

/-- Every partial ordering is an initial part of itself. -/
def refl (C : Type u) [Preorder C] : InitialPart C C where
  take := Projection.refl C
  put := id
  mono := monotone_id
  read _ := rfl
  above _ := le_rfl

/-- A partial ordering is an initial part of every isomorphic one. -/
def ofIso (e : P ≃o C) : InitialPart C P where
  take := projectionOfIso e
  put := e.symm
  mono := e.symm.monotone
  read := e.apply_symm_apply
  above p := (e.symm_apply_apply p).ge

/-- Let C and D be initial parts of P such that all conditions of C belong to D. Then C is an
initial part of D. -/
def within {D : Type u} [Preorder D] (f : InitialPart D P)
    (inside : ∀ c, f.put (f.take (e.put c)) = e.put c) : InitialPart C D where
  take := {
    toFun d := e.take (f.put d)
    mono _ _ l := e.take.mono (f.mono l)
    lift d c l := by
      obtain ⟨p, hp, k⟩ := e.take.lift (f.put d) c l
      exact ⟨f.take p, f.iff.mp hp,
        e.iff.mp ((f.mono (f.take.mono (e.iff.mpr k))).trans_eq (inside c))⟩ }
  put c := f.take (e.put c)
  mono _ _ l := f.take.mono (e.mono l)
  read c := (congrArg e.take (inside c)).trans (e.read c)
  above d := (f.read d).ge.trans (f.take.mono (e.above _))

end InitialPart

namespace PosetName
variable (T : PosetName C X)

/-- A C-name for a partial ordering, read as a P-name, where P projects to C. -/
def pull (e : Projection P C) : PosetName P X where
  le p := T.le (e p)
  refl _ := T.refl _
  mono l := T.mono (e.mono l)
  trans := T.trans
  dense := by
    intro p x y h
    apply T.dense
    intro c l
    obtain ⟨r, hr, k⟩ := e.lift _ _ l
    obtain ⟨s, hs, t⟩ := h r hr
    exact ⟨e s, (e.mono hs).trans k, t⟩

variable {T} in
/-- It is symmetric if T is. -/
theorem IsSymmetric.pull (h : T.IsSymmetric) (e : Projection P C) : (T.pull e).IsSymmetric :=
  fun _ _ _ l ↦ h l

/-- If P projects to C, then P ∗ T projects to C ∗ T. -/
def mapFirst (e : Projection P C) : Projection (T.pull e).TwoStep T.TwoStep where
  toFun s := (e s.1, s.2)
  mono _ _ l := ⟨e.mono l.1, l.2⟩
  lift s t l := by
    obtain ⟨q, k, h⟩ := e.lift s.1 t.1 l.1
    exact ⟨(q, t.2), ⟨k, T.mono h l.2⟩, h, T.refl _ _⟩

/-- If the image of P is dense in C, then the image of P ∗ T is dense in C ∗ T. -/
theorem mapFirst_onto {e : Projection P C} (h : e.HasDenseImage) : (T.mapFirst e).HasDenseImage :=
  fun ⟨c, x⟩ ↦ let ⟨p, hp⟩ := h c; ⟨(p, x), hp, T.refl _ _⟩

/-- If the term forcing of a C-name is closed, then this is also true if the name is read over P,
where P projects to C with a dense image. -/
theorem terms_pull_closed {κ : Cardinal.{u}} {T : PosetName C X} (h : IsLtClosed κ T.TermForcing)
    {e : Projection P C} (on : e.HasDenseImage) : IsLtClosed κ (T.pull e).TermForcing := by
  refine isLtClosed_iff.mpr fun I _ _ _ few f ant ↦ ?_
  obtain ⟨w, hw⟩ := isLtClosed_iff.mp h I few (fun i ↦ ⟨(f i).val⟩) fun i j l a ↦
    T.dense fun r _ ↦ let ⟨x, hx⟩ := on r; ⟨e x, hx, ant l x⟩
  exact ⟨⟨w.val⟩, fun i x ↦ hw i (e x)⟩

/-- A P-name for a partial ordering gives a C-name, where C is an initial part of P: a condition c
forces what its trivial extension `put c` forces. -/
def initial (S : PosetName P X) (e : InitialPart C P) : PosetName C X where
  le p := S.le (e.put p)
  refl _ := S.refl _
  mono l := S.mono (e.mono l)
  trans := S.trans
  dense := by
    intro p x y h
    apply S.dense
    intro q l
    obtain ⟨r, hr, k⟩ := h _ (e.iff.mp l)
    obtain ⟨t, ht, m⟩ := e.take.lift _ _ hr
    exact ⟨t, ht, S.mono (e.iff.mpr m) k⟩

/-- If x is forced to be the largest element, then C is an initial part of the two-step iteration.
-/
def embed (x : X) (top : ∀ c y, T.le c y x) : InitialPart C T.TwoStep where
  take := T.fst
  put c := (c, x)
  mono _ _ l := ⟨l, T.refl _ _⟩
  read _ := rfl
  above _ := ⟨le_rfl, top _ _⟩

variable {S : PosetName P X}

/-- Directed closure passes from a P-name to the corresponding C-name, for an initial part C of P.
-/
theorem IsDirectedClosed.initial (h : S.IsDirectedClosed κ) (e : InitialPart C P) :
    (S.initial e).IsDirectedClosed κ := by
  intro I small f A mono act
  let G (i : I) (p : P) := A i (e.take p)
  have g : S.ForcesDirected f G := by
    intro p i j a b
    obtain ⟨t, ht, k, hk, u, v⟩ := act _ _ _ a b
    obtain ⟨r, hr, l⟩ := e.take.lift _ _ ht
    exact ⟨r, hr, k, mono k l hk, S.mono (e.iff.mpr l) u, S.mono (e.iff.mpr l) v⟩
  obtain ⟨x, hx⟩ := h I small f G (fun i _ _ l ↦ mono i (e.take.mono l)) g
  exact ⟨x, fun i p a ↦ hx i (e.put p) (by simpa [G, e.read])⟩

end PosetName

end Iterations

/-! ### Names for elements

In `PosetName.onNames T` the elements of X are replaced by names for elements of X, which are
compared where both are decided.
-/

namespace Iterations
open Posets
variable {C X : Type u} [Preorder C]

namespace PosetName

/-- The passage to names for elements of X: a condition p forces x ≤ y for two such names if below p
all their values satisfy this. -/
def onNames (T : PosetName C X) : PosetName C (ElementName C X) where
  le p x y := ∀ q ≤ p, ∀ a b, x.read q a → y.read q b → T.le q a b
  refl := by
    intro p x q _ a b e f
    rw [x.unique e f]
    exact T.refl _ _
  trans := by
    intro p x y z a b q l v w hv hw
    apply T.dense
    intro t ht
    obtain ⟨r, hr, u, h⟩ := y.dense t
    have rq := hr.trans ht
    exact ⟨r, hr, T.trans (a r (rq.trans l) v u (x.mono rq hv) h)
      (b r (rq.trans l) u w h (z.mono rq hw))⟩
  mono l h _ k := h _ (k.trans l)
  dense := by
    intro p x y h q l v w hv hw
    apply T.dense
    intro t ht
    obtain ⟨r, hr, e⟩ := h _ (ht.trans l)
    exact ⟨r, hr, e r le_rfl _ _ (x.mono (hr.trans ht) hv) (y.mono (hr.trans ht) hw)⟩

/-- If T is symmetric, then so is the comparison of names. -/
theorem IsSymmetric.onNames {T : PosetName C X} (h : T.IsSymmetric) : T.onNames.IsSymmetric :=
  fun _ _ _ l q hq a b ha hb ↦ h (l q hq b a hb ha)

end PosetName

end Iterations

/-! ### Products of names

The product of two C-names for partial orderings is again such a name, and a partial ordering of the
ground model may be regarded as a C-name.
-/

namespace Iterations
open Posets
variable {C X Y : Type u} [Preorder C]
variable {τ ξ : Cardinal.{u}}

/-- The product of two C-names for partial orderings. -/
def PosetName.prodName (T : PosetName C X) (S : PosetName C Y) : PosetName C (X × Y) where
  le c x y := T.le c x.1 y.1 ∧ S.le c x.2 y.2
  refl _ _ := ⟨T.refl _ _, S.refl _ _⟩
  mono l a := ⟨T.mono l a.1, S.mono l a.2⟩
  trans a b := ⟨T.trans a.1 b.1, S.trans a.2 b.2⟩
  dense h :=
    ⟨T.dense (fun p l ↦ by obtain ⟨q, g, k⟩ := h p l; exact ⟨q, g, k.1⟩),
      S.dense (fun p l ↦ by obtain ⟨q, g, k⟩ := h p l; exact ⟨q, g, k.2⟩)⟩

/-- We forget the second of two names. -/
def PosetName.forget (T : PosetName C X) (S : PosetName C Y) :
    Projection (T.prodName S).TwoStep T.TwoStep where
  toFun s := (s.1, s.2.1)
  mono _ _ h := ⟨h.1, h.2.1⟩
  lift := by
    rintro ⟨c, x, y⟩ ⟨d, z⟩ h
    exact ⟨(d, z, y), ⟨h.1, h.2, S.refl _ _⟩, le_rfl, T.refl _ _⟩

/-- If the term forcings of two names are closed, then so is the one of their product. -/
theorem PosetName.terms_prod_closed {κ : Cardinal.{u}} {T : PosetName C X} {S : PosetName C Y}
    (h : IsLtClosed κ T.TermForcing) (g : IsLtClosed κ S.TermForcing) :
    IsLtClosed κ (T.prodName S).TermForcing :=
  isLtClosed_iff.mpr fun I _ _ _ few f ant ↦
    let ⟨w, hw⟩ := isLtClosed_iff.mp h I few (fun i ↦ ⟨(f i).val.1⟩) fun _ _ l a ↦ (ant l a).1
    let ⟨v, hv⟩ := isLtClosed_iff.mp g I few (fun i ↦ ⟨(f i).val.2⟩) fun _ _ l a ↦ (ant l a).2
    ⟨⟨(w.val, v.val)⟩, fun i a ↦ ⟨hw i a, hv i a⟩⟩

/-- A partial ordering of the ground model, as a name. -/
def PosetName.ofGround (C X : Type u) [Preorder C] [Preorder X] : PosetName C X where
  le _ x y := x ≤ y
  refl _ _ := le_rfl
  trans a b := a.trans b
  mono _ a := a
  dense := by
    intro c x y h
    obtain ⟨_, _, k⟩ := h c le_rfl
    exact k

/-- If T is forced to be <ξ-directed closed and τ ≤ ξ, then T is forced to be <τ-directed closed. -/
theorem PosetName.IsDirectedClosed.mono {T : PosetName C X} (h : T.IsDirectedClosed ξ) (l : τ ≤ ξ) :
    T.IsDirectedClosed τ :=
  fun I few ↦ h I (few.trans_le l)

/-- Directed closure passes to the product of two names. -/
theorem PosetName.IsDirectedClosed.both {T : PosetName C X} {S : PosetName C Y}
    (h : T.IsDirectedClosed ξ) (g : S.IsDirectedClosed ξ) : (T.prodName S).IsDirectedClosed ξ := by
  intro I few f A l dir
  obtain ⟨x, hx⟩ := h I few (fun i ↦ (f i).1) A l (by
    intro c i j a b
    obtain ⟨p, hp, k, hk, u, v⟩ := dir c i j a b
    exact ⟨p, hp, k, hk, u.1, v.1⟩)
  obtain ⟨y, hy⟩ := g I few (fun i ↦ (f i).2) A l (by
    intro c i j a b
    obtain ⟨p, hp, k, hk, u, v⟩ := dir c i j a b
    exact ⟨p, hp, k, hk, u.2, v.2⟩)
  exact ⟨(x, y), fun i p a ↦ ⟨hx i p a, hy i p a⟩⟩

end Iterations

end TreeProperty
