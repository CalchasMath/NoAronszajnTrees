module

public import NoAronszajn.Forcing.KnasterAndFactoring

/-!
# Operations on names for partial orderings

We continue Forcing/TwoStepIterations and collect some operations on names for partial orderings.
The most important ones have to do with conditions whose values are names. This is the situation of
a Mitchell-type forcing M(β,τ,ξ), which will be defined in MitchellForcing/TheForcing. It is a
two-step iteration: the first step adds Cohen subsets of β, and the second step collapses the
ordinals between τ and ξ. In both steps a condition is a partial function with few entries whose
values are names, and it extends another one if their values are forced to be equal. So these are
two forcings of the same kind, and we treat them together. There is nothing difficult here, and the
reader may go on and return when a notion is used.

**The idea.** A C-name for a partial ordering consists of a set X of the ground model and of the
relation "c forces x ≤ y", for conditions c of C and elements x and y of X. There are two ways to
compare x and y. We may ask what one condition c forces, or we may ask what all conditions force.
The second one gives the term forcing. How are they related? Suppose that c forces x ≤ z. Then x
need not lie below z in the term forcing, since other conditions may disagree. But x can be
*corrected*: there is an element w which all conditions force to lie below z, and which c forces to
lie below x. By the maximum principle this is true for every name in the sense of forcing. Here it
has to be proved, because we have fixed the set X. It follows from directed closure. This is the
reason why the product of C with the term forcing projects to the two-step iteration.

Now let X be a set of partial functions whose values are names. More precisely, let A i be a set of
names for every i ∈ I, and let X consist of all functions x with fewer than κ entries such that x(i)
belongs to A i. A condition c forces x ≤ y if x is defined wherever y is, and if c forces that the
values are equal there. In this case there is a better choice than the term forcing. We forget that
the values are names, and we say that x extends y in the ground model if x is a larger function.
This is a partial ordering which we understand well. It is <κ-closed for a regular κ, and for κ < d
it is d-Knaster if all sets A i have fewer than d elements. The step from one ordering to the other
is easy. Suppose that c forces x ≤ z. We take the values of z where z is defined, and the values of
x elsewhere. The new function w extends z, and c forces it to be equivalent to x
(`Iterations.PosetName.fill_equiv`). We only use that equality is a symmetric relation. So we shall
admit names for arbitrary equivalence relations in place of the equality of names.

The last operation is uniform comparison. If P projects to U, then a P-name for a partial ordering
gives us a U-name: a condition of U forces x ≤ y *uniformly* if this is forced by all conditions of
P over it. For a trivial U this is the term forcing. We shall use it whenever a forcing should not
depend on certain Cohen subsets.

## Main definitions

* `Iterations.PosetName.equality`: elements which are compared by equality.
* `Iterations.twoStep`: the iteration of two names, as a name.
* `Iterations.PosetName.CanCorrectNames`: names for elements can be corrected.
* `Iterations.restrictSupport`, `Iterations.fill`: the restriction of a partial function to a set of
  arguments, and the extension of a function by the values of another one.
* `Iterations.withGreatest`: a name for a partial ordering with a new largest element.
* `Iterations.PosetName.all`: a product with full support.
* `LaterName.uniformAlong`: uniform comparison.

## Main results

* `Iterations.PosetName.equality_directedClosed`: names for elements, compared by equality, are
  forced to be directed closed.
* `Iterations.PosetName.IsDirectedClosed.after`: directed closure passes to iterations.
* `Iterations.PosetName.IsDirectedClosed.refines`: directed closure implies that names can be
  corrected.
* `Iterations.PosetName.supportProd_ext`, `Iterations.PosetName.fill_equiv`,
  `Iterations.PosetName.supportProd_lift`: how partial functions whose values are names are compared
  by one condition, and in the ground model.
* `Iterations.PosetName.supportProd_isKnasterAt`, `Iterations.PosetName.supportProd_refines`: the
  term forcing for their partial ordering is Knaster, and names for them can be corrected.
* `LaterName.uniformAlong_directedClosed`: directed closure passes to uniform comparison.
-/

@[expose] public section

open Cardinal Set TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.Iterations
open BV (DirectedClosed)

/-! ### Names which are compared by equality

Let C be a partial ordering and let X be a set of the ground model. We consider C-names for elements
of X, where one name lies below another one if they are forced to be equal. This is a very simple
name for a partial ordering, and both parts of the Mitchell-type forcings are made of it. The other
extreme is a name for a partial ordering in which any two elements are equivalent. We use it when we
want to forget a forcing, and where a definition has to give some value in a case which does not
occur.
-/

section
variable {κ d : Cardinal.{u}} {C X I : Type u} [Preorder C]

namespace PosetName

/-- The C-name for the partial ordering on X in which two elements are comparable only if they are
equal. -/
def equality (C X : Type u) [Preorder C] : PosetName C X where
  le _ x y := x = y
  refl _ _ := rfl
  trans := Eq.trans
  mono _ e := e
  dense := by
    intro c x y h
    obtain ⟨_, _, a⟩ := h c le_rfl
    exact a

/-- Two C-names for elements of X are compared by asking whether they are forced to be equal. This
is a name for an equivalence relation. -/
theorem equality_isSymmetric (C X : Type u) [Preorder C] : (equality C X).onNames.IsSymmetric :=
  IsSymmetric.onNames (T := equality C X) fun _ _ _ ↦ Eq.symm

/-- Let X be nonempty and consider C-names for elements of X, where one name is below another if
they are forced to be equal. A directed family of such names has a lower bound, whatever its size:
names which belong to the directed family are forced to be equal, and there is one name which agrees
with all of them. -/
theorem equality_directedClosed (C X : Type u) [Preorder C] [Nonempty X] (κ : Cardinal.{u}) :
    (equality C X).onNames.IsDirectedClosed κ := by
  intro I _ f A mono active
  -- Let w be the name which takes the value of any member of the family if there is one, and some
  -- fixed value otherwise.
  let R (p : C) (x : X) := (∃ i, A i p ∧ (f i).read p x) ∨ ∀ q ≤ p, ∀ i, ¬A i q
  have dense (p : C) : ∃ q ≤ p, ∃ x, R q x := by
    by_cases k : ∃ q ≤ p, ∃ i, A i q
    · obtain ⟨q, hq, i, hi⟩ := k
      obtain ⟨r, hr, x, h⟩ := (f i).dense q
      exact ⟨r, hr.trans hq, x, .inl ⟨i, mono i hr hi, h⟩⟩
    push Not at k
    exact ⟨p, le_rfl, Classical.arbitrary _, .inr k⟩
  obtain ⟨w, hw⟩ := ElementName.choose R dense
  refine ⟨w, ?_⟩
  -- Claim. If w and f i both have a value at a condition, then the values are equal. For by
  -- directedness both of them agree with a third member of the family.
  intro i p e q l x y hx hy
  obtain ⟨t, ht, ⟨j, hj, g⟩|n⟩ := hw _ _ hx
  · obtain ⟨s, hs, k, _, a, b⟩ := active q j i (mono j ht hj) (mono i l e)
    obtain ⟨r, hr, z, hz⟩ := (f k).dense s
    have rq := hr.trans hs
    have zx : z = x := a r hr _ _ hz ((f j).mono (rq.trans ht) g)
    have zy : z = y := b r hr _ _ hz ((f i).mono rq hy)
    exact zx.symm.trans zy
  exact (n _ ht i (mono i l e)).elim

/-- The name for the partial ordering in which any two conditions are equivalent. -/
def allEquivalent (C X : Type u) [Preorder C] : PosetName C X where
  le _ _ _ := True
  refl _ _ := trivial
  trans _ _ := trivial
  mono _ _ := trivial
  dense _ := trivial

/-- Its term forcing is closed, for trivial reasons. -/
theorem terms_allEquivalent_closed {κ : Cardinal.{u}} :
    IsLtClosed κ (allEquivalent C X).TermForcing :=
  isLtClosed_iff.mpr fun _ _ _ n _ f _ ↦ ⟨f n.some, fun _ _ ↦ trivial⟩

/-- If X is nonempty, then this name is forced to be directed closed, for trivial reasons. -/
theorem allEquivalent_directedClosed [Nonempty X] (κ : Cardinal.{u}) :
    (allEquivalent C X).IsDirectedClosed κ := fun _ _ _ _ _ _ ↦
  ⟨Classical.arbitrary _, fun _ _ _ ↦ trivial⟩

/-- If d is a strong limit cardinal and C and X are smaller than d, then there are fewer than d many
C-names for elements of X. -/
theorem card_elementName_lt (inf : d.IsStrongLimit) (p : #C < d) (x : #X < d) :
    #(ElementName C X) < d := by
  let g (r : ElementName C X) := {z : C × X | r.read z.1 z.2}
  have inj : Function.Injective g := by
    rintro ⟨f, a, b, c⟩ ⟨h, j, k, l⟩ e
    have eq : f = h := by
      funext p x
      exact congrArg (fun s : Set (C × X) ↦ (p, x) ∈ s) e
    subst h
    rfl
  refine (mk_le_of_injective inj).trans_lt ?_
  rw [mk_set]
  exact inf.isStrongPrelimit (prod_small inf.aleph0_le p x)

end PosetName

end

/-! ### Iterations of two names

Let Ṫ be a C-name for a partial ordering, and let Ṙ be a name over C ∗ Ṫ. Then the iteration Ṫ ∗ Ṙ
is given by a C-name, and it is forced to be <κ-directed closed, if both names are.
-/

section
variable {κ : Cardinal.{u}}

/-- The C-name for the iteration T ∗ R, where T is a C-name and R is a name over C ∗ T. A condition
c forces (x,y) ≤ (x',y') if c forces x ≤ x' and (c,x) forces y ≤ y'. -/
def twoStep {C X Y : Type u} [Preorder C] (T : PosetName C X) (R : PosetName T.TwoStep Y) :
    PosetName C (X × Y) where
  le c a b := T.le c a.1 b.1 ∧ R.le (c, a.1) a.2 b.2
  refl c a := ⟨T.refl _ _, R.refl _ _⟩
  trans {c x y z} h k := ⟨T.trans h.1 k.1,
    R.trans h.2 (R.mono (show (show T.TwoStep from (c, x.1)) ≤ (c, y.1) from ⟨le_rfl, h.1⟩) k.2)⟩
  mono {c r x y} l h :=
    ⟨T.mono l h.1, R.mono (show (show T.TwoStep from (r, x.1)) ≤ (c, x.1) from ⟨l, T.refl _ _⟩) h.2⟩
  dense := by
    intro c x y h
    refine ⟨T.dense fun r l ↦ ?_, R.dense ?_⟩
    · obtain ⟨t, m, k⟩ := h r l
      exact ⟨t, m, k.1⟩
    rintro ⟨r, z⟩ ⟨l, m⟩
    obtain ⟨t, n, k⟩ := h r l
    exact ⟨(t, z), ⟨n, T.refl _ _⟩,
      R.mono (show (show T.TwoStep from (t, z)) ≤ (t, x.1) from ⟨le_rfl, T.mono n m⟩) k.2⟩

/-- If T and R are forced to be <κ-directed closed, then so is T ∗ R. -/
theorem PosetName.IsDirectedClosed.after {C X Y : Type u}
    [Preorder C] {T : PosetName C X} {R : PosetName T.TwoStep Y} (h : T.IsDirectedClosed κ)
    (g : R.IsDirectedClosed κ) : (twoStep T R).IsDirectedClosed κ := by
  intro I few f A mono act
  -- First we find a lower bound w for the first coordinates.
  obtain ⟨w, hw⟩ := h I few (fun i ↦ (f i).1) A mono (fun p i j a b ↦ by
    obtain ⟨q, hq, k, hk, e, e'⟩ := act p i j a b
    exact ⟨q, hq, k, hk, e.1, e'.1⟩)
  -- The second coordinates are requested by the conditions (c,x) of C ∗ T such that c requests them
  -- and forces x ≤ w.
  obtain ⟨v, hv⟩ := g I few (fun i ↦ (f i).2) (fun i q ↦ A i q.1 ∧ T.le q.1 q.2 w)
      (fun i p q l a ↦ ⟨mono i l.1 a.1, T.trans l.2 (T.mono l.1 a.2)⟩) (by
    rintro ⟨p, x⟩ i j ⟨a, l⟩ ⟨b, _⟩
    obtain ⟨q, hq, k, hk, e, e'⟩ := act p i j a b
    have m : (show T.TwoStep from (q, x)) ≤ (q, (f k).1) :=
      ⟨le_rfl, T.trans (T.mono hq l) (hw k q hk)⟩
    exact ⟨(q, x), ⟨hq, T.refl _ _⟩, k, ⟨hk, T.mono hq l⟩, R.mono m e.2, R.mono m e'.2⟩)
  exact ⟨(w, v), fun i p a ↦ ⟨hw i p a, hv i (p, w) ⟨a, T.refl _ _⟩⟩⟩

end

/-! ### Correcting names

Let T be a C-name for a partial ordering. Suppose that a condition c forces x ≤ z. Other conditions
need not force this, so x need not lie below z in the term forcing. We say that names can be
corrected if there is always an element w such that c forces w ≤ x, and every condition forces w ≤
z. This is a weak consequence of the maximum principle: let w be x if c belongs to the generic
filter, and z otherwise. The property passes to products and iterations.
-/

section
open Posets
variable {ξ : Cardinal.{u}} {C P X Y : Type u} [Preorder C] [Preorder P]

/-- Say that names for elements of T can be corrected if and only if the following holds. If c
forces x ≤ z, then there is some w such that c forces w ≤ x, and every condition forces w ≤ z. -/
def PosetName.CanCorrectNames (T : PosetName C X) : Prop :=
  ∀ c x z, T.le c x z → ∃ w, T.le c w x ∧ T.ForcedByAll w z

/-- The property passes to the product of two names. -/
theorem PosetName.CanCorrectNames.both {T : PosetName C X} {S : PosetName C Y}
    (h : T.CanCorrectNames) (g : S.CanCorrectNames) : (T.prodName S).CanCorrectNames := by
  intro c x z l
  obtain ⟨a, b, d⟩ := h c x.1 z.1 l.1
  obtain ⟨a', b', d'⟩ := g c x.2 z.2 l.2
  exact ⟨(a, a'), ⟨b, b'⟩, fun p ↦ ⟨d p, d' p⟩⟩

/-- It passes to a name which is read over an initial part C of P. -/
theorem PosetName.CanCorrectNames.initial {S : PosetName P X} (h : S.CanCorrectNames)
    (e : InitialPart C P) : (S.initial e).CanCorrectNames := by
  intro c x z l
  obtain ⟨a, b, d⟩ := h (e.put c) x z l
  exact ⟨a, b, fun p ↦ d _⟩

/-- It passes to a name which is read over a partial ordering P which projects to C. -/
theorem PosetName.CanCorrectNames.pull {S : PosetName C X} (h : S.CanCorrectNames)
    (e : Projection P C) : (S.pull e).CanCorrectNames := by
  intro c x z l
  obtain ⟨a, b, d⟩ := h (e c) x z l
  exact ⟨a, b, fun p ↦ d _⟩

/-- The name T, where the set of its conditions is regarded as a partial ordering of the ground
model, namely the term forcing. -/
def PosetName.wrapped (T : PosetName C X) : PosetName C T.TermForcing where
  le c x y := T.le c x.val y.val
  refl _ _ := T.refl _ _
  trans := T.trans
  mono l := T.mono l
  dense h := T.dense h

/-- This does not affect directed closure. -/
theorem PosetName.IsDirectedClosed.wrapped {T : PosetName C X} (h : T.IsDirectedClosed ξ) :
    T.wrapped.IsDirectedClosed ξ := fun I few f a k g ↦
  let ⟨x, e⟩ := h I few (fun i ↦ (f i).val) a k g
  ⟨⟨x⟩, e⟩

/-- One element may be requested by all conditions below v. -/
theorem PosetName.ForcesDirected.single (T : PosetName C X) (x : X) (v : C) :
    T.ForcesDirected (fun _ : PUnit.{u+1} ↦ x) fun _ p ↦ p ≤ v :=
  fun p _ _ h _ ↦ ⟨p, le_rfl, ⟨⟩, h, T.refl _ _, T.refl _ _⟩

/-- We may add to a request an element m which is requested by all conditions, provided that all
requested elements are forced to lie below m. -/
theorem PosetName.ForcesDirected.option {T : PosetName C X} {I : Type u} {f : I → X}
    {A : I → C → Prop} (dir : T.ForcesDirected f A) {m : X} (le : ∀ i p, A i p → T.le p (f i) m) :
    T.ForcesDirected (fun i : Option I ↦ i.elim m f) fun i p ↦ i.elim True fun i ↦ A i p := by
  rintro p (_|i) (_|j) a b
  · exact ⟨p, le_rfl, none, trivial, T.refl _ _, T.refl _ _⟩
  · exact ⟨p, le_rfl, some j, b, le j p b, T.refl _ _⟩
  · exact ⟨p, le_rfl, some i, a, T.refl _ _, le i p a⟩
  obtain ⟨q, l, k, c⟩ := dir p i j a b
  exact ⟨q, l, some k, c⟩

/-- The enlarged request is again kept by extensions. -/
theorem KeptByExtensions.option {I : Type u} {A : I → C → Prop} (keep : KeptByExtensions A) :
    KeptByExtensions fun (i : Option I) p ↦ i.elim True fun i ↦ A i p := by
  rintro (_|i) p q l a
  exacts [trivial, keep i l a]

/-- Let T be forced to be <ξ-directed closed, and let a family as in the definition be given whose
requested members are forced to lie below m. Then there is a lower bound w such that every condition
forces w ≤ m. -/
theorem PosetName.IsDirectedClosed.below {T : PosetName C X} (h : T.IsDirectedClosed ξ)
    {I : Type u} (few : #(Option I) < ξ) {f : I → X} {A : I → C → Prop} (keep : KeptByExtensions A)
    (dir : T.ForcesDirected f A) {m : X} (le : ∀ i p, A i p → T.le p (f i) m) :
    ∃ w, T.ForcedByAll w m ∧ ∀ i p, A i p → T.le p w (f i) :=
  let ⟨w, hw⟩ := h _ few _ _ keep.option (dir.option le)
  ⟨w, fun p ↦ hw none p trivial, fun i ↦ hw (some i)⟩

/-- Let ξ be infinite. If T is forced to be <ξ-directed closed, then names for elements of T can be
corrected. -/
theorem PosetName.IsDirectedClosed.refines {T : PosetName C X} (h : T.IsDirectedClosed ξ)
    (inf : ℵ₀ ≤ ξ) : T.CanCorrectNames := fun c x _ l ↦
  let ⟨w, a, b⟩ := h.below ((mk_lt_aleph0 _).trans_le inf) (fun _ _ _ l k ↦ l.trans k)
    (.single T x c) fun _ _ a ↦ T.mono a l
  ⟨w, b ⟨⟩ c le_rfl, a⟩

/-- If names can be corrected for R and for R', then also for the iteration R ∗ R'. -/
theorem refines_after {F Z Z' : Type u} [Preorder F] {R : PosetName F Z}
    {R' : PosetName R.TwoStep Z'} (h : R.CanCorrectNames) (g : R'.CanCorrectNames) :
    (twoStep R R').CanCorrectNames := by
  intro c x z l
  obtain ⟨w, a, b⟩ := h c x.1 z.1 l.1
  obtain ⟨w', a', b'⟩ := g (c, x.1) x.2 z.2 l.2
  exact ⟨(w, w'), ⟨a, R'.mono (show (show R.TwoStep from (c, w)) ≤ (c, x.1) from ⟨le_rfl, a⟩) a'⟩,
    fun p ↦ ⟨b p, b' _⟩⟩

end

/-! ### Restriction to a set of coordinates

Often we are interested in the coordinates in some set S only, for instance in all coordinates
before some a < ξ. The restriction of a partial function x to S is again a partial function, whose
support is contained in S. Two functions can be combined: we take the values of the first one on S,
and the values of the second one elsewhere. For the residual forcing in MitchellForcing/TheForcing
we need a variant, where the restriction is regarded as a function on S. At the end we change the
value at a single coordinate.
-/

section
open TauCeti.Forcing.LtPartialFunction
variable {κ : Cardinal.{u}} {I C : Type u} [Preorder C] {A : I → Type u}

/-- The restriction of an element of the product to the coordinates in S. -/
def restrictSupport (S : Set I) (x : SmallSupport κ A) : SmallSupport κ A :=
  ⟨fun i ↦ if i ∈ S then x.lookup i else none, by
    refine (mk_le_mk_of_subset ?_).trans_lt x.mk_dom_lt
    intro i hi
    by_cases g : i ∈ S
    · rw [Set.mem_ofPred, ite_eq_left g] at hi
      exact mem_dom.mpr hi
    simp [g] at hi⟩

/-- The restriction of x to S has the value b at i if and only if i belongs to S and x has this
value. -/
theorem lookup_restrict {S : Set I} {x : SmallSupport κ A} {i b} :
    (restrictSupport S x).lookup i = some b ↔ i ∈ S ∧ x.lookup i = some b := by
  by_cases g : i ∈ S <;> simp [restrictSupport, g]

/-- The support of the restriction is contained in S. -/
theorem restrictSupport_dom (S : Set I) (x : SmallSupport κ A) : (restrictSupport S x).dom ⊆ S := by
  intro i h
  obtain ⟨_, e⟩ := mem_dom_iff_exists.mp h
  exact (lookup_restrict.mp e).1

/-- If x extends y, then the restriction of x to S extends the restriction of y. -/
theorem restrictSupport_mono (S : Set I) {x y : SmallSupport κ A} (l : x ≤ y) :
    restrictSupport S x ≤ restrictSupport S y :=
  le_def.mpr fun _ _ e ↦
    lookup_restrict.mpr ⟨(lookup_restrict.mp e).1, le_def.mp l (lookup_restrict.mp e).2⟩

/-- If the domain of x is contained in S, then x is its own restriction to S. -/
theorem restrictSupport_eq_self {S : Set I} {x : SmallSupport κ A} (h : x.dom ⊆ S) :
    restrictSupport S x = x := by
  apply LtPartialFunction.ext
  intro i
  by_cases b : i ∈ S
  · exact ite_eq_left b
  exact (ite_eq_right b).trans (lookup_eq_none_iff.mpr (fun t ↦ b (h t))).symm

/-- For an infinite κ, the element which agrees with x on S and with y elsewhere. -/
def combine (inf : ℵ₀ ≤ κ) (S : Set I) (x y : SmallSupport κ A) : SmallSupport κ A :=
  ⟨fun i ↦ if i ∈ S then x.lookup i else y.lookup i, by
    have few := (mk_union_le _ _).trans_lt (add_lt_of_lt inf x.mk_dom_lt y.mk_dom_lt)
    refine (mk_le_mk_of_subset ?_).trans_lt few
    intro i hi
    by_cases g : i ∈ S
    · rw [Set.mem_ofPred, ite_eq_left g] at hi
      exact Or.inl (mem_dom.mpr hi)
    rw [Set.mem_ofPred, ite_eq_right g] at hi
    exact Or.inr (mem_dom.mpr hi)⟩

/-- The restriction of x to S, as a function on S. -/
def toSubtype (S : Set I) (x : SmallSupport κ A) : SmallSupport κ (fun i : S ↦ A i) :=
  ⟨fun i ↦ x.lookup i, (mk_preimage_of_injective Subtype.val {i | (x.lookup i).isSome}
    Subtype.val_injective).trans_lt x.mk_lt⟩

/-- For an infinite κ, the function which agrees with y on S and with x elsewhere. -/
def glueOn (inf : ℵ₀ ≤ κ) (S : Set I) (y : SmallSupport κ (fun i : S ↦ A i))
    (x : SmallSupport κ A) : SmallSupport κ A :=
  ⟨fun i ↦ if h : i ∈ S then y.lookup ⟨i, h⟩ else x.lookup i, by
    refine (mk_le_mk_of_subset (t := Subtype.val '' y.dom ∪ x.dom) fun i hi ↦ ?_).trans_lt
      ((mk_union_le _ _).trans_lt
        (add_lt_of_lt inf (mk_image_le.trans_lt y.mk_dom_lt) x.mk_dom_lt))
    by_cases h : i ∈ S
    · rw [Set.mem_ofPred, dite_eq_left h] at hi
      exact .inl ⟨⟨i, h⟩, mem_dom.mpr hi, rfl⟩
    rw [Set.mem_ofPred, dite_eq_right h] at hi
    exact .inr (mem_dom.mpr hi)⟩

/-- On S this function has the values of y. -/
theorem glueOn_mem {inf : ℵ₀ ≤ κ} {S : Set I} {y : SmallSupport κ (fun i : S ↦ A i)}
    {x : SmallSupport κ A} {i : I} (h : i ∈ S) : (glueOn inf S y x).lookup i = y.lookup ⟨i, h⟩ :=
  dite_eq_left h

/-- Elsewhere it has the values of x. -/
theorem glueOn_notMem {inf : ℵ₀ ≤ κ} {S : Set I} {y : SmallSupport κ (fun i : S ↦ A i)}
    {x : SmallSupport κ A} {i : I} (h : i ∉ S) : (glueOn inf S y x).lookup i = x.lookup i :=
  dite_eq_right h

/-- The condition c forces x ≤ y if it forces this for the restrictions to S and at every coordinate
outside of S. -/
theorem PosetName.supportProd_le_of {T : ∀ i, PosetName C (A i)} (S : Set I) {c : C}
    {x y : SmallSupport κ A}
    (h : (supportProd κ fun i : S ↦ T i).le c (toSubtype S x) (toSubtype S y))
    (g : ∀ i ∉ S, ∀ b, y.lookup i = some b → ∃ a, x.lookup i = some a ∧ (T i).le c a b) :
    (supportProd κ T).le c x y := fun i b e ↦ by
  by_cases m : i ∈ S
  · exact h ⟨i, m⟩ b e
  exact g i m b e

/-- Conversely, if c forces x ≤ y, then it forces this for the restrictions to S. -/
theorem PosetName.toSubtype_mono {T : ∀ i, PosetName C (A i)} (S : Set I) {c : C}
    {x y : SmallSupport κ A} (h : (supportProd κ T).le c x y) :
    (supportProd κ fun i : S ↦ T i).le c (toSubtype S x) (toSubtype S y) :=
  fun i b e ↦ h i b e

/-- The restriction to S of the function which agrees with y on S is y. -/
theorem toSubtype_glueOn (inf : ℵ₀ ≤ κ) (S : Set I) (y : SmallSupport κ (fun i : S ↦ A i))
    (x : SmallSupport κ A) : toSubtype S (glueOn inf S y x) = y :=
  LtPartialFunction.ext fun i ↦ glueOn_mem (inf := inf) i.property

namespace PosetName
variable {T : ∀ i, PosetName C (A i)}

/-- If c forces x ≤ y, then it forces the same for the restrictions of x and y to S. -/
theorem restrict_mono (S : Set I) {c : C} {x y : SmallSupport κ A}
    (h : (supportProd κ T).le c x y) :
    (supportProd κ T).le c (restrictSupport S x) (restrictSupport S y) := by
  intro i b e
  obtain ⟨m, e⟩ := lookup_restrict.mp e
  obtain ⟨a, ha, l⟩ := h i b e
  exact ⟨a, lookup_restrict.mpr ⟨m, ha⟩, l⟩

open Function

/-- The element x of the product with its coordinate at i replaced by v, where κ is infinite. -/
def changeAt (inf : ℵ₀ ≤ κ) (x : SmallSupport κ A) (i : I) (v : A i) : SmallSupport κ A :=
  ⟨update x.lookup i (some v), by
    have k : #(insert i x.dom : Set I) < κ :=
      mk_insert_le.trans_lt (add_lt_of_lt inf x.mk_dom_lt (one_lt_aleph0.trans_le inf))
    refine (mk_le_mk_of_subset ?_).trans_lt k
    intro j h
    by_cases e : j = i
    · exact Or.inl e
    rw [Set.mem_ofPred, update_of_ne e] at h
    exact Or.inr (mem_dom.mpr h)⟩

/-- The new value at i is v. -/
theorem here (inf : ℵ₀ ≤ κ) (x : SmallSupport κ A) (i : I) (v : A i) :
    (changeAt inf x i v).lookup i = some v := update_self _ _ _

/-- The other values are not changed. -/
theorem away (inf : ℵ₀ ≤ κ) (x : SmallSupport κ A) {i j : I} (v : A i) (ne : j ≠ i) :
    (changeAt inf x i v).lookup j = x.lookup j := update_of_ne ne _ _

end PosetName

end

/-! ### Functions which are compared by equivalence relations

For every i ∈ I let T i be a name for an equivalence relation on A i. In our applications A i is a
set of names, and two names are equivalent if they are forced to be equal. We consider the product
of the T i with supports of size less than κ. Its elements are partial functions, and there is a
second way to compare them, which belongs to the ground model: a larger function is an extension.

How are the two orderings related? Every condition forces that an extension of y lies below y. For
the converse suppose that c forces x ≤ a. Then x need not be an extension of a, since it may use
other names for the same values. We repair this: we take the values of a where a is defined, and the
values of x elsewhere. The new function is an extension of a, and c forces it to be equivalent to x.
In particular names can be corrected.
-/

section
open TauCeti.Forcing.LtPartialFunction
variable {κ : Cardinal.{u}} {C I : Type u} [Preorder C] {A : I → Type u} {a x y : SmallSupport κ A}

/-- For an infinite κ, the function which agrees with a on the support of a, and with x elsewhere.
-/
def fill (inf : ℵ₀ ≤ κ) (a x : SmallSupport κ A) : SmallSupport κ A := combine inf a.dom a x

variable {inf : ℵ₀ ≤ κ}

/-- It has the values of a. -/
theorem fill_of_left {i b} (e : a.lookup i = some b) : (fill inf a x).lookup i = some b :=
  (ite_eq_left (mem_dom_iff_exists.mpr ⟨b, e⟩)).trans e

/-- Each of its values is a value of a, or it is a value of x at an argument where a is not defined.
-/
theorem fill_cases {i b} (e : (fill inf a x).lookup i = some b) :
    a.lookup i = some b ∨ i ∉ a.dom ∧ x.lookup i = some b := by
  by_cases h : i ∈ a.dom
  · exact .inl ((ite_eq_left h).symm.trans e)
  exact .inr ⟨h, (ite_eq_right h).symm.trans e⟩

/-- It extends a. -/
theorem fill_le_left : fill inf a x ≤ a := le_def.mpr fun _ _ ↦ fill_of_left

/-- It extends x if a and x are compatible as functions. -/
theorem fill_le_right (h : ∃ z, z ≤ a ∧ z ≤ x) : fill inf a x ≤ x := le_def.mpr fun i b e ↦ by
  by_cases m : i ∈ a.dom
  · obtain ⟨z, l, l'⟩ := h
    exact (ite_eq_left m).trans ((lookup_eq_of_le l m).symm.trans (le_def.mp l' e))
  exact (ite_eq_right m).trans e

namespace PosetName
variable {T : ∀ i, PosetName C (A i)} {c : C}

/-- Every condition forces that an extension of y lies below y. -/
theorem supportProd_ext (l : x ≤ y) : (supportProd κ T).ForcedByAll x y :=
  fun _ i b e ↦ ⟨b, le_def.mp l e, (T i).refl _ _⟩

/-- If c forces x ≤ a, then it forces that x is equivalent to the extension of a by values of x. -/
theorem fill_equiv (sym : ∀ i, (T i).IsSymmetric) (h : (supportProd κ T).le c x a) :
    (supportProd κ T).ForcesEquiv c (fill inf a x) x := by
  refine ⟨fun i b e ↦ ?_, fun i b e ↦ ?_⟩
  · by_cases m : i ∈ a.dom
    · obtain ⟨b', hb⟩ := mem_dom_iff_exists.mp m
      exact ⟨b', fill_of_left hb, sym i (supportProd_le_at h hb e)⟩
    exact ⟨b, (ite_eq_right m).trans e, (T i).refl _ _⟩
  rcases fill_cases e with e | ⟨_, e⟩
  exacts [h i b e, ⟨b, e, (T i).refl _ _⟩]

/-- So there is an extension w of a such that c forces w ≤ x. -/
theorem supportProd_lift (inf : ℵ₀ ≤ κ) (sym : ∀ i, (T i).IsSymmetric)
    (h : (supportProd κ T).le c x a) : ∃ w ≤ a, (supportProd κ T).le c w x :=
  ⟨fill inf a x, fill_le_left, (fill_equiv sym h).1⟩

/-- Let κ be infinite and κ < d. If there are fewer than d possible values at each argument, then
the term forcing for this product is d-Knaster. -/
theorem supportProd_isKnasterAt {d : Cardinal.{u}} (inf : ℵ₀ ≤ κ) (lt : κ < d)
    (few : ∀ i, #(A i) < d) : Posets.IsKnasterAt d (supportProd κ T).TermForcing :=
  (Posets.IsKnasterAt.sparse inf lt few).pull (fun x ↦ x.val) fun _ _ ⟨z, a, b⟩ ↦
    ⟨⟨z⟩, supportProd_ext a, supportProd_ext b⟩

/-- Names for elements of this product can be corrected. -/
theorem supportProd_refines (inf : ℵ₀ ≤ κ) (sym : ∀ i, (T i).IsSymmetric) :
    (supportProd κ T).CanCorrectNames := fun _ _ _ h ↦
  let ⟨w, l, k⟩ := supportProd_lift inf sym h
  ⟨w, k, supportProd_ext l⟩

end PosetName

end

/-! ### A new largest element

A name for a partial ordering need not have a largest element. But we may always add one, and
directed closure is not affected.
-/

section
variable {κ : Cardinal.{u}} {C Y : Type u} [Preorder C]

/-- The name T with a new largest element. -/
def withGreatest (T : PosetName C Y) : PosetName C (Option Y) where
  le c
    | _, none => True
    | none, some _ => False
    | some x, some y => T.le c x y
  refl
    | _, none => trivial
    | c, some x => T.refl c x
  trans := by
    rintro c (_|x) (_|y) (_|z) h k <;> simp_all
    exact T.trans h k
  mono := by
    rintro c r (_|x) (_|y) l h <;> simp_all
    exact T.mono l h
  dense := by
    rintro c (_|x) (_|y) h
    · trivial
    · obtain ⟨_, _, k⟩ := h c le_rfl; exact k
    · trivial
    exact T.dense h

/-- If T is forced to be <κ-directed closed, then this remains true if a new largest element is
added. -/
theorem withGreatest_directedClosed {T : PosetName C Y} (h : T.IsDirectedClosed κ) :
    (withGreatest T).IsDirectedClosed κ := by
  intro I few f A m act
  have get {c : C} : ∀ {x y : Option Y}, (withGreatest T).le c x y → ∀ hy : y.isSome,
      ∃ hx : x.isSome, T.le c (x.get hx) (y.get hy)
    | some _, some _, l, _ => ⟨rfl, l⟩
  -- We take a lower bound for those requested conditions which are different from the new element.
  obtain ⟨w, hw⟩ := h {i // (f i).isSome} ((mk_subtype_le _).trans_lt few) (fun i ↦ (f i).get i.2)
    (fun i ↦ A i) (fun i ↦ m i) fun p i j a b ↦
      have ⟨q, l, k, c, x, y⟩ := act p i j a b
      ⟨q, l, ⟨k, (get x i.2).1⟩, c, (get x i.2).2, (get y j.2).2⟩
  refine ⟨some w, fun i p a ↦ ?_⟩
  have low (hi : (f i).isSome) : T.le p w ((f i).get hi) := hw ⟨i, hi⟩ p a
  cases e : f i with
  | none => trivial
  | some y => simp only [e] at low; exact low rfl

end

/-! ### Full products

For a family of names for partial orderings we also need the partial ordering of all functions whose
values belong to these partial orderings, without any restriction on the supports.
-/

namespace PosetName
variable {Z K₀ : Type u} [Preorder K₀] {A : Z → Type u}

/-- The name for the partial ordering of all functions on Z whose value at z is an element of the
partial ordering R z. -/
def all (R : ∀ z, PosetName K₀ (A z)) : PosetName K₀ (∀ z, A z) where
  le c x y := ∀ z, (R z).le c (x z) (y z)
  refl _ _ z := (R z).refl _ _
  trans h g z := (R z).trans (h z) (g z)
  mono l h z := (R z).mono l (h z)
  dense h z := (R z).dense fun r l ↦ (h r l).imp fun _ g ↦ ⟨g.1, g.2 z⟩

end PosetName

end TreeProperty.Iterations

/-! ### Uniform comparison

Let υ be a projection from P to U, and let N be a P-name for a partial ordering. A condition c of U
forces that x extends y uniformly if this is forced by all conditions of P whose projection to U
extends c. We obtain a U-name for a partial ordering on the same set. If U is trivial, this is the
term forcing for N; in general it lies between the name and its term forcing. The definition will be
used in the part PreparedCardinals.
-/

namespace TreeProperty.LaterName
open Iterations
variable {U P D : Type u} [Preorder U] [Preorder P] (N : PosetName P D) (υ : Posets.Projection P U)

/-- The uniform comparison of the elements of N along the projection υ. A condition c of U forces x
≤ y if and only if all conditions of P whose projection extends c force it. -/
def uniformAlong : PosetName U D where
  le c x y := ∀ p, υ p ≤ c → N.le p x y
  refl _ _ _ _ := N.refl _ _
  trans h k p l := N.trans (h p l) (k p l)
  mono l h p k := h p (k.trans l)
  dense := by
    intro c x y h p l
    apply N.dense
    intro q hq
    obtain ⟨t, ht, k⟩ := h (υ q) ((υ.mono hq).trans l)
    obtain ⟨r, hr, e⟩ := υ.lift q t ht
    exact ⟨r, hr, k r e⟩

variable {N}

/-- If N is forced to be <κ-directed closed, then so is the uniform comparison of its elements along
any projection. -/
theorem uniformAlong_directedClosed {κ : Cardinal.{u}} (h : N.IsDirectedClosed κ) :
    (uniformAlong N υ).IsDirectedClosed κ := by
  intro I small f A per act
  obtain ⟨w, hw⟩ := h I small f (fun i b ↦ A i (υ b)) (fun i b c l a ↦ per i (υ.mono l) a) (by
    intro p i j hi hj
    obtain ⟨q, l, k, hk, u, v⟩ := act _ i j hi hj
    obtain ⟨p', l', m⟩ := υ.lift p q l
    exact ⟨p', l', k, per k m hk, u p' m, v p' m⟩)
  exact ⟨w, fun i p a q hq ↦ hw i q (per i hq a)⟩

end TreeProperty.LaterName
