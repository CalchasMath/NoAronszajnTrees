module

public import NoAronszajn.Forcing.NamesAndQuotients

/-!
# Collapsing and preserving cardinals, in terms of names

A forcing is judged by what it does to cardinals. It collapses some of them, it preserves others, or
it gives a regular cardinal a short cofinal sequence. In the usual presentation these are statements
about the extension. We want to have them as statements about names. The reason is that in the later
parts we work with partial orderings and algebras only. The models are needed just once, in order to
draw the conclusion in BooleanModels/ThreeProperties.

**The idea.** A name for a partial function F from X to Y is nothing but a matrix f with entries in
B, where f x y = ‖F(x) = y‖, and f x y ⊓ f x z = 0 for y ≠ z. An arbitrary matrix f is a partial
function only with a certain Boolean value. The value of "X is mapped onto Y" is the join, over all
matrices f, of the value of "f is a partial function with the range Y". This is `ontoVal B X Y`. In
the same way `cofinalVal B X κ` is the value of "X is mapped cofinally into κ". So B collapses Y to
X if the first value is 1, and B preserves the regularity of κ if the second one is 0 for every set
X of size less than κ.

We shall see in BooleanModels/CardinalsInTheUniverse that such a statement is true in the model of
an ultrafilter U if its value belongs to U, and that for `ontoVal` the converse holds as well. But
for most of the proof we do not need the models. It suffices to know how these values behave under
homomorphisms. A complete homomorphism from A to B sends a matrix over A to a matrix over B, and so
the values can only increase (`map_rangeVal_le`). In BooleanModels/Goodness we shall find conditions
under which they are preserved.

## Main definitions

* `rangeVal`, `ontoVal`, `cofinalVal`: the Boolean value of the statement that there is a partial
  function with a given kind of range; the values of "X is mapped onto Y" and of "X is mapped
  cofinally into κ".
* `fewVal`, `FewSubsetNames`: the Boolean value of the statement that X has fewer than κ subsets;
  one list of at most a names suffices for all subsets of X.
* `Posets.SurjectionName`: a name for a partial function from I onto X, in terms of conditions.
* `Posets.Collapses`: a partial ordering adds maps from μ onto all ordinals between μ and d.
* `Posets.FiniteSequence`: the partial ordering of the finite sequences of elements of X.

## Main results

* `cofinalityAtLeast_iff`: the cofinality of κ is at least δ if and only if the values of "X is
  mapped cofinally into κ" are 0 for all sets X of size less than δ.
* `ontoVal_eq_top`: a name for a function which has the range Y with Boolean value 1.
* `ontoVal_inf_rangeVal_le`: the composition of two functions. It follows that a larger set is
  mapped onto a smaller one if this is true for the given sets (`ontoVal_mono`).
* `map_rangeVal_le`, `rangeVal_up`: the values under complete homomorphisms.
* `Posets.Collapses.ontoVal_eq_top`: collapses by a partial ordering in terms of its completion.
* `Posets.ontoVal_countable`: the finite sequences of elements of X make X countable.
-/

@[expose] public section

open Cardinal Order TauCeti.Forcing
open scoped Classical
universe u v
noncomputable section

namespace TreeProperty

/-! ### The Boolean value of the statement that there is a function

Let R be a relation on Y. The value `rangeVal B X R` says that there is a partial function f from X
to Y such that every y ∈ Y is related to some value of f. We use it for two relations. If R is
equality, then the statement says that f maps X onto Y. If R is the ordering of a cardinal κ, then
it says that the range of f is cofinal in κ.
-/

section
variable {B X Y : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

/-- The Boolean value of "f is a partial function". -/
def functionVal (f : X → Y → B) : B := ⨅ x, ⨅ y, ⨅ z, ⨅ _ : y ≠ z, (f x y ⊓ f x z)ᶜ

/-- If f is a partial function, then x does not have two different values y and z. -/
theorem functionVal_le (f : X → Y → B) (x : X) {y z : Y} (n : y ≠ z) :
    functionVal f ≤ (f x y ⊓ f x z)ᶜ :=
  (iInf_le _ x).trans ((iInf_le _ y).trans ((iInf_le _ z).trans (iInf_le _ n)))

/-- For a name of a partial function this value is 1. -/
theorem functionVal_eq_top {f : X → Y → B} (h : IsSingleValued f) : functionVal f = ⊤ := by
  simp only [functionVal, iInf_eq_top, compl_eq_top]
  exact h

/-- Every matrix becomes a name for a partial function if we cut its entries down to the value of "f
is a partial function". -/
theorem isSingleValued_cut (f : X → Y → B) : IsSingleValued fun x y ↦ functionVal f ⊓ f x y := by
  intro x y z n
  rw [← inf_inf_distrib_left, ← disjoint_iff]
  exact (disjoint_compl_left (a := f x y ⊓ f x z)).mono_left (functionVal_le f x n)

/-- The Boolean value of "there is a partial function f from X to Y such that every y is related by
R to some value of f". -/
def rangeVal (B : Type u) [CompleteBooleanAlgebra B] (X : Type u) (R : Y → Y → Prop) : B :=
  ⨆ f : X × Y → B, functionVal (fun x y ↦ f (x, y)) ⊓ ⨅ y, ⨆ x, ⨆ z, ⨆ _ : R y z, f (x, z)

/-- The Boolean value of "some partial function maps X onto Y". -/
def ontoVal (B X Y : Type u) [CompleteBooleanAlgebra B] : B :=
  rangeVal B X ((· = ·) : Y → Y → Prop)

/-- The Boolean value of "some partial function maps X cofinally into κ", that is, its range is
unbounded in κ. -/
def cofinalVal (B X : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : B :=
  rangeVal B X ((· ≤ ·) : Idx κ → Idx κ → Prop)

/-- If X is mapped onto κ, then it is mapped cofinally into κ. -/
theorem ontoVal_le_cofinalVal : ontoVal B X (Idx κ) ≤ cofinalVal B X κ :=
  iSup_mono fun _ ↦ inf_le_inf_left _ (iInf_mono fun _ ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦
    iSup_mono' fun e ↦ ⟨e.le, le_rfl⟩)

/-- If f is a name for a partial function, then the value of "the range of f is as required" is at
most the value of "there is such a function". -/
theorem le_rangeVal {R : Y → Y → Prop} {f : X → Y → B} (one : IsSingleValued f) :
    (⨅ y, ⨆ x, ⨆ z, ⨆ _ : R y z, f x z) ≤ rangeVal B X R :=
  le_iSup_of_le (fun p ↦ f p.1 p.2) (le_inf (le_top.trans (functionVal_eq_top one).ge) le_rfl)

/-- The cofinality of κ is at least δ in V^B if and only if, for every set X of size less than δ,
the value of "X is mapped cofinally into κ" is 0. -/
theorem cofinalityAtLeast_iff {δ : Cardinal.{u}} :
    CofinalityAtLeast B δ κ ↔ ∀ X : Type u, #X < δ → cofinalVal B X κ = ⊥ := by
  -- The complement of the value of "f is bounded" is the value of "the range of f is cofinal".
  have unbounded {X : Type u} (f : X → Idx κ → B) :
      (⨆ j, belowValue f j)ᶜ = ⨅ j, ⨆ x, ⨆ z, ⨆ _ : j ≤ z, f x z := by
    simp only [belowValue, compl_iSup, compl_iInf, compl_compl]
  refine ⟨fun h X l ↦ iSup_eq_bot.mpr fun f ↦ le_bot_iff.mp ?_, fun h X l f one ↦ ?_⟩
  -- We cut the matrix f down to the value of "f is a partial function".
  · have b := congrArg compl (h X l _ (isSingleValued_cut fun x y ↦ f (x, y)))
    rw [unbounded, compl_top] at b
    refine le_trans (le_iInf fun j ↦ ?_) b.le
    simp only [← inf_iSup_eq]
    exact inf_le_inf_left _ (iInf_le _ j)
  apply compl_eq_bot.mp
  rw [unbounded]
  exact le_bot_iff.mp ((le_rangeVal one).trans (h X l).le)

/-- If f is a name for a partial function, and the range of f is as required with Boolean value 1,
then the value of "there is such a function" is 1. -/
theorem rangeVal_eq_top {R : Y → Y → Prop} {f : X → Y → B} (one : IsSingleValued f)
    (h : ∀ y, (⨆ x, ⨆ z, ⨆ _ : R y z, f x z) = ⊤) : rangeVal B X R = ⊤ :=
  top_unique ((iInf_eq_top.mpr h).ge.trans (le_rangeVal one))

/-- If f is a name for a partial function which has the range Y with Boolean value 1, then X is
mapped onto Y with Boolean value 1. -/
theorem ontoVal_eq_top {f : X → Y → B} (one : IsSingleValued f) (h : ∀ y, (⨆ x, f x y) = ⊤) :
    ontoVal B X Y = ⊤ :=
  rangeVal_eq_top one fun y ↦ by simpa only [iSup_iSup_eq_right] using h y

/-- If there is such a function in V, then the value is 1. (We give the function by its graph r.) -/
theorem rangeVal_of_graph {R : Y → Y → Prop} (r : X → Y → Prop)
    (one : ∀ x y z, r x y → r x z → y = z) (h : ∀ y, ∃ x z, r x z ∧ R y z) :
    rangeVal B X R = ⊤ := by
  refine rangeVal_eq_top (f := fun x y ↦ if r x y then ⊤ else ⊥) (fun x y z n ↦ ?_) fun y ↦ ?_
  · by_cases a : r x y
    · simp [mt (one x y z a) n]
    simp [a]
  obtain ⟨x, z, hx, hz⟩ := h y
  exact top_unique (le_iSup_of_le x (le_iSup_of_le z (le_iSup_of_le hz (by simp [hx]))))

/-- If Y is not larger than X, then X is mapped onto Y with Boolean value 1. -/
theorem ontoVal_of_le (h : #Y ≤ #X) : ontoVal B X Y = ⊤ := by
  obtain ⟨e⟩ := h
  exact rangeVal_of_graph (fun x y ↦ e y = x) (fun x y z a b ↦ e.injective (a.trans b.symm))
    fun y ↦ ⟨e y, y, rfl, rfl⟩

/-- The composition of two partial functions. If X is mapped onto Y, and if there is a function on Y
with a given kind of range, then there is such a function on X. -/
theorem ontoVal_inf_rangeVal_le {Z : Type u} {R : Z → Z → Prop} :
    ontoVal B X Y ⊓ rangeVal B Y R ≤ rangeVal B X R := by
  simp only [ontoVal, rangeVal, iSup_iSup_eq_right, iSup_inf_eq]
  refine iSup_le fun f ↦ ?_
  rw [inf_iSup_eq]
  refine iSup_le fun g ↦ ?_
  -- We cut the matrices f and g down, so that they are names for partial functions. The composition
  -- has the value z at x if, for some y, the first function has the value y at x and the second one
  -- has the value z at y.
  let f' x y := functionVal (fun x y ↦ f (x, y)) ⊓ f (x, y)
  let g' y z := functionVal (fun y z ↦ g (y, z)) ⊓ g (y, z)
  have one : IsSingleValued fun x z ↦ ⨆ y, f' x y ⊓ g' y z := by
    intro x z z' n
    simp only [iSup_inf_eq, inf_iSup_eq, iSup_eq_bot]
    intro y' y
    rw [inf_inf_inf_comm]
    by_cases e : y = y'
    · rw [e, isSingleValued_cut _ _ _ _ n, inf_bot_eq]
    · rw [isSingleValued_cut (fun x y ↦ f (x, y)) x y y' e, bot_inf_eq]
  refine le_trans (le_iInf fun z ↦ ?_) (le_rangeVal one)
  refine (inf_le_inf_left _ (inf_le_inf_left _ (iInf_le _ z))).trans ?_
  simp only [inf_iSup_eq]
  refine iSup_le fun y ↦ iSup₂_le fun z' r ↦
    (inf_le_inf_right _ (inf_le_inf_left _ (iInf_le _ y))).trans ?_
  rw [inf_iSup_eq, iSup_inf_eq]
  exact iSup_mono fun x ↦ le_iSup₂_of_le z' r (le_iSup (fun y ↦ f' x y ⊓ g' y z') y)

/-- If X is mapped onto Y, and Y is mapped onto Z, then X is mapped onto Z. -/
theorem ontoVal_trans {Z : Type u} (h : ontoVal B X Y = ⊤) (k : ontoVal B Y Z = ⊤) :
    ontoVal B X Z = ⊤ :=
  top_unique ((inf_eq_top_iff.mpr ⟨h, k⟩).ge.trans ontoVal_inf_rangeVal_le)

/-- The value can only increase if X is replaced by a larger set. -/
theorem rangeVal_mono {X' : Type u} {R : Y → Y → Prop} (h : #X ≤ #X') :
    rangeVal B X R ≤ rangeVal B X' R :=
  (le_inf (le_top.trans (ontoVal_of_le h).ge) le_rfl).trans ontoVal_inf_rangeVal_le

/-- If X is mapped onto Y, then every set which is at least as large as X is mapped onto every set
which is at most as large as Y. -/
theorem ontoVal_mono {X' Y' : Type u} (h : #X ≤ #X') (k : #Y' ≤ #Y) :
    ontoVal B X Y ≤ ontoVal B X' Y' :=
  ((rangeVal_mono h).trans (le_inf le_rfl (le_top.trans (ontoVal_of_le k).ge))).trans
    ontoVal_inf_rangeVal_le

/-- A complete homomorphism sends matrices over A to matrices over B. So the image of the value in A
is at most the value in B. -/
theorem map_rangeVal_le {A : Type u} [CompleteBooleanAlgebra A] (L : CompleteLatticeHom A B)
    {R : Y → Y → Prop} : L (rangeVal A X R) ≤ rangeVal B X R := by
  simp only [rangeVal, functionVal, map_iSup, map_iInf, map_inf, map_compl]
  exact iSup_le fun f ↦ le_iSup_of_le (L ∘ f) le_rfl

/-- So if the value in A is 1, then the value in B is 1 as well. -/
theorem rangeVal_up {A : Type u} [CompleteBooleanAlgebra A] (L : CompleteLatticeHom A B)
    {R : Y → Y → Prop} (h : rangeVal A X R = ⊤) : rangeVal B X R = ⊤ :=
  top_unique ((by rw [h, map_top] : ⊤ ≤ L (rangeVal A X R)).trans (map_rangeVal_le L))

/-! ### Few subsets

A name for a subset of X is a function from X to B, and there may be very many of them. What counts
is how many of them are different in the extension. The first notion is a Boolean value: X has fewer
than κ subsets. The second one is a property of B: one list of at most a names suffices.
-/

/-- The Boolean value of the statement that X has fewer than κ subsets: for some i < κ there is a
list of names f y for subsets of X, indexed by the y < i, such that every name g for a subset of X
is equal to one of them. (Here a name for a subset of X is a function from X to B.) -/
def fewVal (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) (X : Type u) : B :=
  ⨆ i : Idx κ, ⨆ f : Set.Iio i → X → B, ⨅ g : X → B, ⨆ y, ⨅ x, bihimp (g x) (f y x)

/-- The list may have any index set of size less than κ. If an element q of B forces that every
subset of X is on the list, then q forces that X has fewer than κ subsets. -/
theorem le_fewVal {q : B} (size : #Y < κ) (f : Y → X → B)
    (all : ∀ g : X → B, q ≤ ⨆ y, ⨅ x, bihimp (g x) (f y x)) : q ≤ fewVal B κ X := by
  -- The index set of the list has a bijection to the set of all y < i, for some i < κ.
  obtain ⟨i, hi⟩ : ∃ i : Idx κ, #Y = #(Set.Iio i) :=
    ⟨Posets.stage _ (ord_lt_ord.mpr size), by simp [mk_predecessors]⟩
  obtain ⟨e⟩ := Cardinal.eq.mp hi
  refine le_iSup_of_le i (le_iSup_of_le (fun y ↦ f (e.symm y)) (le_iInf fun g ↦ ?_))
  exact (all g).trans_eq
    (e.symm.surjective.iSup_comp (g := fun y ↦ ⨅ x, bihimp (g x) (f y x))).symm

/-- There are at most a names for subsets of X such that, with Boolean value 1, every name for a
subset of X is equal to one of them. (Which one it is need not be decided, of course.) -/
def FewSubsetNames (B : Type v) [CompleteBooleanAlgebra B] (X : Type u) (a : Cardinal.{u}) : Prop :=
  ∃ T : Type u, #T ≤ a ∧ ∃ code : T → X → B, ∀ f : X → B, (⨆ t, ⨅ x, bihimp (f x) (code t x)) = ⊤

end

/-! ### Equivalence below b, and decisions

We add two rules for later use: one for the value of "u if and only if v", and one for the
conditions which decide whether a statement is true.
-/

/-- Below every condition p some condition r decides whether v holds. -/
theorem decide_bit {P : Type u} [Preorder P] {B : Type v} [CompleteBooleanAlgebra B]
    (b : CompletionMap P B) (p : P) (v : B) : ∃ r ≤ p, b r ≤ v ∨ b r ≤ vᶜ := by
  by_cases h : b p ⊓ v = ⊥
  · exact ⟨p, le_rfl, Or.inr (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h))⟩
  obtain ⟨r, hr, h'⟩ := b.exists_le_apply_le_of_inf_ne_bot h
  exact ⟨r, hr, Or.inl h'⟩

namespace BV
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- The equivalence of u and v holds below b if and only if u and v have the same meet with b. -/
theorem imp_eq {b u v : B} : b ≤ bihimp u v ↔ b ⊓ u = b ⊓ v := by
  rw [le_bihimp_iff]
  constructor
  · rintro ⟨h, k⟩
    exact inf_congr_left ((inf_comm _ _).le.trans h) ((inf_comm _ _).le.trans k)
  intro e
  exact ⟨(inf_comm _ _).le.trans (e.ge.trans inf_le_right),
    (inf_comm _ _).le.trans (e.le.trans inf_le_right)⟩

end BV

/-! ### Collapses by a partial ordering

In the parts on forcing we work with partial orderings instead of algebras. There a name for a map
from I onto X is a relation between conditions, elements of I and elements of X: the condition p
forces that the value at i is x. In this form collapses pass along projections without any
computation.
-/

namespace Posets
open Set
variable {μ d : Cardinal.{u}} {P D X I F : Type u} [Preorder P] [Preorder F] {B : Type u}
    [CompleteBooleanAlgebra B]

/-- A P-name for a partial function from I onto X: `read p i x` says that p forces the value at i to
be x. -/
structure SurjectionName (P I X : Type u) [Preorder P] where
  read : P → I → X → Prop
  mono : ∀ {p q i x}, q ≤ p → read p i x → read q i x
  unique : ∀ {p i x y}, read p i x → read p i y → x = y
  /-- Below every condition some condition decides that x is a value. -/
  hit : ∀ p x, ∃ q ≤ p, ∃ i, read q i x

namespace SurjectionName
variable (L : SurjectionName P I X)

/-- A name over P gives a name over F, for a projection π from F to P. -/
def pull (π : Projection F P) : SurjectionName F I X where
  read p := L.read (π p)
  mono l := L.mono (π.mono l)
  unique := L.unique
  hit := by
    intro p x
    obtain ⟨q, hq, i, e⟩ := L.hit (π p) x
    obtain ⟨r, hr, h⟩ := π.lift p q hq
    exact ⟨r, hr, i, L.mono h e⟩

/-- The composition of the partial function with a surjection g of V. -/
def cover (g : X → D) (onto : Function.Surjective g) : SurjectionName P I D where
  read p i d := ∃ x, L.read p i x ∧ g x = d
  mono l := by rintro ⟨x, h, e⟩; exact ⟨x, L.mono l h, e⟩
  unique := by
    rintro _ _ _ _ ⟨x, h, rfl⟩ ⟨y, e, rfl⟩
    exact congrArg g (L.unique h e)
  hit := by
    intro p d
    obtain ⟨x, hx⟩ := onto d
    obtain ⟨q, hq, i, h⟩ := L.hit p x
    exact ⟨q, hq, i, x, h, hx⟩

/-- The Boolean value of "the value at i is x" in a completion of P. -/
def val (b : CompletionMap P B) (i : I) (x : X) := event b fun p ↦ L.read p i x

/-- These values form a name for a partial function from I to X. -/
theorem single (b : CompletionMap P B) : IsSingleValued (L.val b) := by
  intro i x y ne
  exact event_disjoint b (fun l ↦ L.mono l) (fun l ↦ L.mono l) (fun _ h e ↦ ne (L.unique h e))

/-- In a completion of P, every x is a value of the partial function with Boolean value 1. -/
theorem covers (b : CompletionMap P B) (x : X) : (⨆ i, L.val b i x) = ⊤ := by
  refine top_unique (b.le_of_forall_le_imp_le fun _ _ ↦ b.le_of_forall_le_exists_le ?_)
  intro p _
  obtain ⟨q, hq, i, h⟩ := L.hit p x
  exact ⟨q, hq, le_iSup_of_le i (event_of b h)⟩

end SurjectionName

/-- Say that P collapses the ordinals between μ and d to μ if and only if for every ordinal i < d
with |i| > μ there is a P-name for a partial function from μ onto i. Note that d itself may be
collapsed as well. -/
def Collapses (P : Type u) [Preorder P] (μ d : Cardinal.{u}) :=
  ∀ i : Idx d, μ < i.toOrd.val.card → Nonempty (SurjectionName P (Idx μ) i.toOrd.val.ToType)

/-- If F projects to P and P collapses the ordinals between μ and d to μ, then so does F. -/
theorem Collapses.pull (π : Projection F P) (h : Collapses P μ d) : Collapses F μ d :=
  fun i k ↦ ⟨(h i k).some.pull π⟩

/-- If P collapses the ordinals between μ and d to μ, then in V^P every set of size less than d is
an image of μ. -/
theorem Collapses.ontoVal_eq_top (h : Collapses P μ d) (b : CompletionMap P B) (small : #X < d) :
    ontoVal B (Idx μ) X = ⊤ := by
  by_cases e : #X ≤ μ
  · exact ontoVal_of_le (e.trans (mk_ord_toType _).ge)
  let i : Idx d := Ordinal.ToType.mk ⟨(#X).ord, ord_lt_ord.mpr small⟩
  have eq : i.toOrd.val.card = #X := by simp [i]
  obtain ⟨N⟩ := h i (by rw [eq]; exact lt_of_not_ge e)
  exact top_unique ((TreeProperty.ontoVal_eq_top (N.single b) (N.covers b)).ge.trans
    (ontoVal_mono le_rfl (by rw [mk_toType, eq])))

/-! ### Making a set countable

The simplest collapse adds a map from ω onto a given set X. Its conditions are the finite sequences
of elements of X.
-/

/-- A finite sequence of elements of X. The longer sequences are the stronger conditions. -/
structure FiniteSequence (X : Type u) where
  list : List X

/-- A finite sequence p extends q if q is an initial segment of p. -/
instance : Preorder (FiniteSequence X) where
  le p q := q.list <+: p.list
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ h k := k.trans h

/-- An infinite set X has at most |X| finite sequences. -/
theorem mk_finiteSequence_le (inf : ℵ₀ ≤ #X) : #(FiniteSequence X) ≤ #X :=
  have _ : Infinite X := infinite_iff.mpr inf
  (mk_le_of_injective (f := FiniteSequence.list) fun ⟨_⟩ ⟨_⟩ e ↦ congrArg _ e).trans
    (mk_list_eq_mk X).le

/-- The generic sequence is a map from ω onto X. -/
def genericSequence (X : Type u) : SurjectionName (FiniteSequence X) (ULift.{u} ℕ) X where
  read p n x := p.list[n.down]? = some x
  mono := by
    rintro p q ⟨n⟩ x ⟨t, e⟩ h
    rw [← e]
    exact List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1 ▸ h
  unique h k := Option.some.inj (h.symm.trans k)
  hit p x := ⟨⟨p.list ++ [x]⟩, List.prefix_append _ _, ⟨p.list.length⟩, by simp⟩

/-- If F projects to this partial ordering, then X is countable in the extension by F. -/
theorem ontoVal_countable (π : Projection F (FiniteSequence X)) (b : CompletionMap F B) :
    ontoVal B (Idx ℵ₀) X = ⊤ :=
  let N := (genericSequence X).pull π
  top_unique ((TreeProperty.ontoVal_eq_top (N.single b) (N.covers b)).ge.trans
    (ontoVal_mono (by simp) le_rfl))

end Posets

end TreeProperty
