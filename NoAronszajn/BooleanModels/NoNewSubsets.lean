module

public import Mathlib.Order.CompleteLatticeIntervals
public import NoAronszajn.BooleanModels.CollapseAndPreservation

/-!
# Extensions which add no new subsets

Let L be a complete homomorphism from a complete Boolean algebra B to another one, D. If L is
injective we may think of B as a complete subalgebra of D, and of V^D as an extension of V^B. When
does every subset of a given set T in V^D belong to V^B? In this chapter we give a definition and
some criteria. Why is this so useful? Functions between small sets, trees of small height and width,
and their branches are given by subsets of small sets. So, roughly, if there are no new subsets of
small sets, then V^B and V^D have the same functions, trees and branches of this kind.

**The idea.** We express the property without mentioning extensions. A D-name for a subset of T is
nothing but a function f from T to D. We ask that below densely many elements of D the function f
agrees with the image of a function from T to B (`StageMaps.AddsNoSubsets`). In other words, the
values of "f is the image of g", for all functions g from T to B, have the join 1. If L is given by
a projection of partial orderings which adds no new short sequences in the usual sense, then L has
this property for all small sets T.

The chapter contains some more tools about complete homomorphisms. The first one is the projection
of an element p of D to B, that is, the least x in B with p ≤ L x. The last results concern a
commuting square of complete homomorphisms. Let D be an extension of B which adds no new subsets of
small sets, let A be another extension of B, and let C be an extension of both. If C has a small
dense set over D which consists of elements of A, then C adds no new subsets of small sets to A.

## Main definitions

* `ConeAlgebra.algebra`, `ConeAlgebra.restrict`: the algebra B↾b, and the homomorphism from B to it.
  `ConeHom.restrictHom`: the homomorphism from A↾a to B↾b which is given by one from A to B.
* `StageMaps.projection`: the projection of c to B, that is, the least x in B with c ≤ L x.
* `BV.inducedHom`: the complete homomorphism of completions which is given by a projection of
  partial orderings.
* `StageMaps.AddsNoSubsets`: a complete homomorphism adds no new subsets of T.
* `StageMaps.IsDenseOver`, `StageMaps.HasDenseSubset`: a family of elements of D is dense in the
  quotient D/B; there is such a family with at most a members.
* `StageMaps.leValue`: the value in B of the statement x ≤ y about elements of the quotient D/B.

## Main results

* `inducedHom_injective`: the homomorphism `BV.inducedHom` is injective if the image of the
  projection is dense.
* `StageMaps.addsNoSubsets_iff`: the definition in terms of a join.
* `StageMaps.AddsNoSubsets.le_fewVal`: such an extension of a small algebra has few subsets of T.
* `StageMaps.addsNoSubsets_of_projection`: if a projection of partial orderings adds no new short
  sequences, then the homomorphism of the completions adds no new subsets of small sets.
* `StageMaps.addsNoSubsets_square`: the property passes to the opposite side of a commuting square,
  if the last corner has a small dense set over one of the others.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u v w
noncomputable section

namespace TreeProperty

/-! ### The algebra B↾b

The elements x ≤ b form a complete Boolean algebra B↾b. It is the image of B under the complete
homomorphism which sends x to b ⊓ x.
-/

namespace BV.ConeAlgebra
variable {B : Type u} [CompleteBooleanAlgebra B] {b x y : B}

/-- The complete Boolean algebra B↾b of all elements below b. The complement of x is b ⊓ xᶜ. -/
scoped instance algebra (b : B) : CompleteBooleanAlgebra (↥(Iic b)) where
  compl x := ⟨b ⊓ (x.val)ᶜ, inf_le_left⟩
  inf_compl_le_bot x := by
    change x.val ⊓ (b ⊓ x.valᶜ) ≤ ⊥
    exact (inf_le_inf_left _ inf_le_right).trans inf_compl_eq_bot.le
  top_le_sup_compl x := by
    change b ≤ x.val ⊔ (b ⊓ x.valᶜ)
    rw [sup_inf_left, sup_compl_eq_top, inf_top_eq]
    exact le_sup_right

/-- The complete homomorphism from B onto B↾b which sends x to b ⊓ x. -/
def restrict (b : B) : CompleteLatticeHom B (↥(Iic b)) where
  toFun x := ⟨b ⊓ x, inf_le_left⟩
  map_sSup' S := by
    apply Subtype.ext
    rw [Set.Iic.coe_sSup, image_image]
    change b ⊓ sSup S = sSup ((fun x ↦ b ⊓ x) '' S)
    rw [inf_sSup_eq, sSup_image]
  map_sInf' S := by
    apply Subtype.ext
    rw [Set.Iic.coe_sInf, image_image]
    change b ⊓ sInf S = b ⊓ sInf ((fun x ↦ b ⊓ x) '' S)
    apply le_antisymm
    · refine le_inf inf_le_left (le_sInf ?_)
      rintro _ ⟨x, t, rfl⟩
      exact inf_le_inf_left _ (sInf_le t)
    refine le_inf inf_le_left (le_sInf fun x l ↦ ?_)
    exact inf_le_right.trans ((sInf_le (mem_image_of_mem _ l)).trans inf_le_right)

/-- As an element of B, the image of x under the restriction to b is b ⊓ x. -/
theorem coe (b x : B) : (restrict b x).val = b ⊓ x := rfl

/-- An element t ≤ b is the image of itself. -/
theorem section_eq (t : Iic b) : restrict b t.val = t :=
  Subtype.ext (inf_eq_right.mpr t.property)

/-- The restriction to b is surjective. -/
theorem onto (b : B) : Function.Surjective (restrict b) :=
  fun t ↦ ⟨t.val, section_eq t⟩

/-- The image of y is the largest element of B↾b if and only if b ≤ y. -/
theorem full_iff : restrict b y = ⊤ ↔ b ≤ y := by
  rw [Set.Iic.eq_top_iff, coe, inf_eq_left]

end BV.ConeAlgebra

/-! ### The homomorphism from A↾a to B↾b

If b ≤ L a, then L gives a complete homomorphism from A↾a to B↾b.
-/

namespace ConeHom
open BV
open scoped BV.ConeAlgebra
variable {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
variable (L : CompleteLatticeHom A B) {a : A} {b : B}

/-- The homomorphism from A↾a to B↾b which sends x to b ⊓ L x, for b ≤ L a. -/
def restrictHom (h : b ≤ L a) : CompleteLatticeHom (↥(Iic a)) (↥(Iic b)) where
  toFun x := ConeAlgebra.restrict b (L x.val)
  map_sSup' s := by
    rw [Set.Iic.coe_sSup, map_sSup, map_sSup, image_image, image_image]
  map_sInf' s := by
    rw [Set.Iic.coe_sInf, map_inf, map_inf, ConeAlgebra.full_iff.mpr h, top_inf_eq, map_sInf,
      map_sInf, image_image, image_image]

/-- Restriction to a followed by this homomorphism is L followed by restriction to b. -/
theorem commutes (h : b ≤ L a) (x : A) :
    restrictHom L h (ConeAlgebra.restrict a x) = ConeAlgebra.restrict b (L x) := by
  change ConeAlgebra.restrict b (L (a ⊓ x)) = _
  rw [map_inf, map_inf, ConeAlgebra.full_iff.mpr h, top_inf_eq]

end ConeHom

/-! ### The projection to A

For p in B the projection of p to A is the least x in A with p ≤ L x. In terms of forcing this is
the value of "p is not 0 in the quotient B/A". The projection is the left adjoint of L.
-/

namespace StageMaps
variable {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (L : CompleteLatticeHom A B) {p : B}

/-- The projection of p to A, that is, the least x in A with p ≤ L x. -/
def projection (p : B) := sInf {x | p ≤ L x}

/-- The projection is the left adjoint of L: the projection of p is at most x if and only if p ≤ L
x. -/
theorem projection_le_iff : GaloisConnection (projection L) L := by
  intro p x
  refine ⟨fun h ↦ le_trans ?_ (OrderHomClass.mono L h), fun h ↦ sInf_le h⟩
  unfold projection
  rw [map_sInf, sInf_image]
  exact le_iInf₂ fun _ h ↦ h

/-- The projection of 0 is 0. -/
theorem projection_bot : projection L ⊥ = ⊥ := le_bot_iff.mp ((projection_le_iff L _ _).mpr bot_le)

/-- A nonzero element has a nonzero projection. -/
theorem projection_ne_bot (n : p ≠ ⊥) : projection L p ≠ ⊥ :=
  fun e ↦ n (le_bot_iff.mp (((projection_le_iff L _ _).mp e.le).trans_eq (map_bot L)))

/-- The projection is linear over A: the projection of L x ⊓ p is the meet of x with the projection
of p. -/
theorem projection_cut (x : A) (p : B) : projection L (L x ⊓ p) = x ⊓ projection L p := by
  apply eq_of_forall_ge_iff
  intro c
  rw [projection_le_iff L _ _, inf_comm, ← le_himp_iff, inf_comm, ← le_himp_iff,
    projection_le_iff L _ _, map_himp]

/-- The image of x meets p if and only if x meets the projection of p. -/
theorem projection_cut_ne (x : A) (p : B) : L x ⊓ p ≠ ⊥ ↔ x ⊓ projection L p ≠ ⊥ := by
  rw [← projection_cut]
  exact ⟨projection_ne_bot L, fun n e ↦ n ((congrArg (projection L) e).trans (projection_bot L))⟩

/-- If p ⊓ L x ≤ L y, then the meet of the projection of p with x is at most y. -/
theorem projection_inf {x y : A} (l : p ⊓ L x ≤ L y) : projection L p ⊓ x ≤ y := by
  rw [inf_comm, ← projection_cut, inf_comm]
  exact (projection_le_iff L _ _).mpr l

/-- If L is surjective, then the projection of x is mapped to x. -/
theorem map_projection (onto : Function.Surjective L) (x : B) : L (projection L x) = x := by
  refine le_antisymm ?_ ((projection_le_iff L).le_u_l _)
  obtain ⟨a, rfl⟩ := onto x
  exact OrderHomClass.mono L ((projection_le_iff L _ _).mpr le_rfl)

/-- A nonzero b which lies below the projection of x is compatible with x. -/
theorem inf_map_ne_bot {b : A} {x : B} (l : b ≤ projection L x) (n : b ≠ ⊥) : x ⊓ L b ≠ ⊥ :=
  (inf_comm x _).trans_ne ((projection_cut_ne L b x).mpr (by rwa [inf_eq_left.mpr l]))

end StageMaps

/-! ### The homomorphism given by a projection

Let π be a projection from F to P, and let A and B be completions of P and F. The following is
standard. For x in A take the join of the images of all conditions f such that π f forces x. This
gives a complete homomorphism from A to B. If the image of π is dense, then it is injective.
-/

namespace BV
open Posets
variable {P F : Type u} [Preorder P] [Preorder F] {A B : Type u} [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra B]
variable (π : Projection F P) (l : CompletionMap P A) (m : CompletionMap F B)

/-- A condition f of F forces that the projection of some condition in the generic filter forces x
if and only if the projection of f forces x. -/
theorem event_projection (x : A) (f : F) :
    m f ≤ event m (fun f ↦ l (π f) ≤ x) ↔ l (π f) ≤ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ event_of m (A := fun y ↦ l (π y) ≤ x) h⟩
  have k := (event_iff m (fun y ↦ l (π y) ≤ x) (fun t u ↦ (l.monotone (π.mono t)).trans u) f).mp h
  -- Every extension of π f has a further extension which is the projection of an extension of f.
  apply l.le_of_forall_le_exists_le
  intro p e
  obtain ⟨g, v, w⟩ := π.lift _ p e
  obtain ⟨r, t, z⟩ := k _ v
  exact ⟨_, (π.mono t).trans w, z⟩

/-- The complete homomorphism from a completion A of P to a completion B of F which is given by the
projection π from F to P. It sends x to the value of "the projection of some condition in the
generic filter forces x". -/
def inducedHom : CompleteLatticeHom A B where
  toFun x := event m fun f ↦ l (π f) ≤ x
  map_sSup' S := by
    rw [sSup_image]
    refine le_antisymm (m.le_of_forall_le_imp_le ?_)
      (iSup₂_le fun _ h ↦ event_mono m fun _ k ↦ k.trans (le_sSup h))
    -- Suppose that f forces the image of a supremum. Then π f forces the supremum. So below every
    -- extension of f there is one which forces the image of one of the members.
    intro f t
    have w := (event_projection π l m _ f).mp t
    apply m.le_of_forall_le_exists_le
    intro g u
    have v := (l.monotone (π.mono u)).trans w
    rw [sSup_eq_iSup] at v
    obtain ⟨p, r, x, k⟩ := exists_le_component l _ v
    obtain ⟨a, h, d, k⟩ := l.apply_le_iSup_iff.mp k p le_rfl
    obtain ⟨z, b, c⟩ := π.lift g a (h.trans r)
    exact ⟨z, b, le_iSup₂_of_le x d ((event_projection π l m _ _).mpr ((l.monotone c).trans k))⟩
  map_sInf' S := by
    rw [sInf_image]
    refine le_antisymm (le_iInf₂ fun _ h ↦ event_mono m fun _ k ↦ k.trans (sInf_le h))
      (m.le_of_forall_le_imp_le fun f t ↦ (event_projection π l m _ f).mpr ?_)
    exact le_sInf fun x u ↦ (event_projection π l m x f).mp (t.trans (iInf₂_le x u))

/-- A condition f of F forces the image of x if and only if its projection π f forces x. -/
theorem le_inducedHom_iff (x : A) (f : F) : m f ≤ inducedHom π l m x ↔ l (π f) ≤ x :=
  event_projection _ _ _ _ _

variable {π} in
/-- If the projection π has a dense image, then this homomorphism is injective. -/
theorem _root_.TreeProperty.inducedHom_injective (a : π.HasDenseImage) :
    Function.Injective (inducedHom π l m) := by
  have mono {v w : A} (k : inducedHom π l m v ≤ inducedHom π l m w) : v ≤ w := by
    refine l.le_of_forall_le_imp_le fun p h ↦ l.le_of_forall_le_exists_le fun q u ↦ ?_
    obtain ⟨t, e⟩ := a q
    exact ⟨_, e, (le_inducedHom_iff _ _ _ _ t).mp
      (((le_inducedHom_iff π l m v t).mpr ((l.monotone (e.trans u)).trans h)).trans k)⟩
  exact fun _ _ e ↦ le_antisymm (mono e.le) (mono e.ge)

end BV

/-! ### Homomorphisms which add no new subsets

This is the main notion of the chapter. Let L be a complete homomorphism from B to D. We want to
say, without generic filters, that every subset of T in V^D belongs to V^B. A D-name for a subset of
T is a function from T to D. We ask that it agrees, below densely many elements of D, with the image
of a B-name. Nothing is said about the kernel of L.
-/

namespace StageMaps
open BV
open scoped BV.ConeAlgebra
variable {B D E S T : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra D]
    [CompleteBooleanAlgebra E] {a : Cardinal.{u}} (L : CompleteLatticeHom B D)

/-- Say that D adds no new subsets of T to V^B if and only if for every function f from T to D, and
every p ≠ 0, there are a nonzero q ≤ p and a function g from T to B such that f i and L (g i) agree
below q, for all i in T. Here f is a D-name for a subset of T, and g is a B-name for the same set.
Note that L need not be injective. -/
def AddsNoSubsets (T : Type u) :=
  ∀ f : T → D, ∀ p : D, p ≠ ⊥ → ∃ q ≤ p, q ≠ ⊥ ∧ ∃ g : T → B, ∀ i, q ⊓ f i = q ⊓ L (g i)

variable {L}

/-- D adds no new subsets of T if and only if for every name f for a subset of T the values of "f is
the image of g", for all B-names g, have the join 1. -/
theorem addsNoSubsets_iff :
    AddsNoSubsets L T ↔ ∀ f : T → D, (⨆ g : T → B, ⨅ i, bihimp (f i) (L (g i))) = ⊤ := by
  refine ⟨fun h f ↦ by_contra fun n ↦ ?_, fun h f p n ↦ ?_⟩
  · obtain ⟨q, l, z, g, e⟩ := h f _ (mt compl_eq_bot.mp n)
    have w : q ≤ ⨆ g : T → B, ⨅ i, bihimp (f i) (L (g i)) :=
      le_iSup_of_le g (le_iInf fun i ↦ BV.imp_eq.mpr (e i))
    exact z (le_bot_iff.mp ((le_inf w l).trans inf_compl_eq_bot.le))
  · have w : p ⊓ (⨆ g : T → B, ⨅ i, bihimp (f i) (L (g i))) ≠ ⊥ := by rwa [h f, inf_top_eq]
    rw [inf_iSup_eq] at w
    obtain ⟨g, j⟩ := not_forall.mp (mt iSup_eq_bot.mpr w)
    exact ⟨_, inf_le_left, j, g, fun i ↦ BV.imp_eq.mp (inf_le_right.trans (iInf_le _ i))⟩

/-- If D adds no new subsets of T, then it adds no new subsets of any set of at most the same size.
-/
theorem AddsNoSubsets.mono (h : AddsNoSubsets L T) (l : #S ≤ #T) : AddsNoSubsets L S := by
  obtain ⟨e⟩ := l
  intro f p n
  obtain ⟨q, r, z, g, k⟩ := h (Function.extend e f ⊥) p n
  exact ⟨q, r, z, g ∘ e, fun i ↦ by rw [Function.comp_apply, ← k, e.injective.extend_apply]⟩

/-- If D adds no new subsets of the cardinal a, then it adds no new subsets of any set of size at
most a. -/
theorem AddsNoSubsets.of_card_le (h : AddsNoSubsets L (Idx a)) (l : #S ≤ a) : AddsNoSubsets L S :=
  h.mono (l.trans_eq (mk_ord_toType a).symm)

/-- A surjective homomorphism adds no new subsets of any set. -/
theorem addsNoSubsets_of_surjective (s : Function.Surjective L) : AddsNoSubsets L T := by
  intro f p n
  choose g h using fun i ↦ s (f i)
  exact ⟨p, le_rfl, n, g, fun i ↦ by rw [h]⟩

/-- If two homomorphisms add no new subsets of T, then neither does their composition. -/
theorem AddsNoSubsets.comp {M : CompleteLatticeHom D E} (l : AddsNoSubsets M T)
    (h : AddsNoSubsets L T) : AddsNoSubsets (M.comp L) T := by
  intro f p n
  obtain ⟨q, r, d, g, e⟩ := l f _ n
  obtain ⟨c, s, t, u, w⟩ := h g _ (projection_ne_bot M d)
  refine ⟨q ⊓ M c, inf_le_left.trans r, inf_map_ne_bot M s t, u, fun i ↦ ?_⟩
  rw [inf_right_comm, e, inf_right_comm, inf_assoc, ← map_inf, w, map_inf, ← inf_assoc]
  rfl

/-- If the composition of two homomorphisms adds no new subsets of T, then neither does the second
one. -/
theorem AddsNoSubsets.of_comp {M : CompleteLatticeHom D E} (h : AddsNoSubsets (M.comp L) T) :
    AddsNoSubsets M T := by
  intro f p n
  obtain ⟨q, l, z, g, e⟩ := h f p n
  exact ⟨q, l, z, L ∘ g, e⟩

/-- Let D↾q add no new subsets of T to V^B. If there are fewer than κ functions from T to B, then q
forces that T has fewer than κ subsets. -/
theorem AddsNoSubsets.le_fewVal {κ : Cardinal.{u}} {q : D} {L : CompleteLatticeHom B ↥(Iic q)}
    (h : AddsNoSubsets L T) (few : #(T → B) < κ) : q ≤ fewVal D κ T := by
  refine TreeProperty.le_fewVal few (fun g x ↦ (L (g x)).val) fun f ↦ ConeAlgebra.full_iff.mp ?_
  have e := addsNoSubsets_iff.mp h fun x ↦ ConeAlgebra.restrict q (f x)
  simpa only [map_iSup, map_iInf, map_bihimp, ConeAlgebra.section_eq] using e

open Posets in
/-- Let π be a projection from F to P which adds no new sequences of length less than a. Then the
homomorphism from any completion of P to any completion of F which is given by π adds no new subsets
of sets of size less than a. -/
theorem addsNoSubsets_of_projection {P F : Type u} [Preorder P] [Preorder F] {π : Projection F P}
    (l : CompletionMap P B) (m : CompletionMap F D) (h : AddsNoSequences π a) (few : #T < a) :
    AddsNoSubsets (inducedHom π l m) T := by
  intro f d nd
  -- We regard the elements f i as names n i for truth values. This is a sequence of length less
  -- than a. So there is a condition r below which it is given by names g i for the smaller forcing.
  choose n hn using fun i ↦ ElementName.choose_mono
    (fun p (x : ULift.{u} Bool) ↦ m p ≤ if x.down then f i else (f i)ᶜ) (fun p ↦ by
      obtain ⟨r, k, e | e⟩ := decide_bit m p (f i)
      · exact ⟨r, k, ⟨true⟩, e⟩
      · exact ⟨r, k, ⟨false⟩, e⟩) fun k h ↦ (m.monotone k).trans h
  obtain ⟨p, k⟩ := m.exists_le nd
  obtain ⟨r, rp, g, same⟩ := h _ _ few n p
  -- Claim. The values b i of "the name g i for a truth value is true" are as required.
  let b i x := event l fun q ↦ (g i).read q x
  refine ⟨m r, (m.monotone rp).trans k, m.ne_bot r, fun i ↦ b i ⟨true⟩,
    fun i ↦ imp_eq.mp (m.le_of_forall_le_exists_le fun v vr ↦ ?_)⟩
  -- Every extension v of r has an extension s which decides both f i and g i, and the two decisions
  -- agree.
  obtain ⟨q, h, y, e⟩ := (g i).dense (π v)
  obtain ⟨w, wv, z⟩ := π.lift _ q h
  obtain ⟨s, sw, x, ok⟩ := (n i).dense w
  have e := (g i).mono ((π.mono sw).trans z) e
  obtain rfl := same i s (sw.trans (wv.trans vr)) x y ok e
  have t : m s ≤ inducedHom π l m (b i x) := (le_inducedHom_iff _ _ _ _ _).mpr (event_of l e)
  have ok := hn i s x ok
  refine ⟨s, sw.trans wv, ?_⟩
  rcases x with ⟨_ | _⟩
  · have c : b i ⟨false⟩ ≤ (b i ⟨true⟩)ᶜ := le_compl_iff_disjoint_right.mpr
      (disjoint_iff.mpr (ElementName.single l g i _ _ (by simp)))
    have t := (t.trans (OrderHomClass.mono _ c)).trans_eq (map_compl _ _)
    rw [← compl_bihimp_compl]
    exact le_bihimp_iff.mpr ⟨inf_le_right.trans ok, inf_le_right.trans t⟩
  · exact le_bihimp_iff.mpr ⟨inf_le_right.trans ok, inf_le_right.trans t⟩

end StageMaps

/-! ### Dense subsets of a quotient

Let K be a complete homomorphism from B to D, and let f be a family of elements of D. We call f
dense in the quotient D/B if the elements of the form K b ⊓ f i are dense in D. We need this notion
at the end of this chapter and in the part BooleanExtensions.
-/

namespace StageMaps
variable {B D : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra D]

/-- Say that the family f is dense in the quotient D/B if and only if below every nonzero element of
D there is a nonzero element of the form K b ⊓ f i. -/
def IsDenseOver (K : CompleteLatticeHom B D) {T : Type u} (f : T → D) :=
  ∀ z, z ≠ ⊥ → ∃ i b, K b ⊓ f i ≠ ⊥ ∧ K b ⊓ f i ≤ z

/-- Say that the quotient D/B has a dense subset of size at most a if and only if some family with
at most a members is dense in it. -/
def HasDenseSubset (K : CompleteLatticeHom B D) (a : Cardinal.{u}) : Prop :=
  ∃ (T : Type u) (f : T → D), #T ≤ a ∧ IsDenseOver K f

/-! ### Values of inequalities

Let K be a complete homomorphism from B to D, and let x and y be elements of D. The statement x ≤ y,
understood in the quotient D/B, has a Boolean value in B: it is the greatest b such that x ≤ y holds
below K b.
-/

/-- The Boolean value of the statement x ≤ y in the quotient D/B: the greatest b with K b ⊓ x ≤ y.
-/
def leValue (K : CompleteLatticeHom B D) (x y : D) : B := sSup {b | K b ⊓ x ≤ y}

/-- For a fixed x the value of x ≤ y, as a function of y, is the right adjoint of the map which
sends b to K b ⊓ x. -/
theorem gc_map_inf_leValue (K : CompleteLatticeHom B D) (x : D) :
    GaloisConnection (fun b ↦ K b ⊓ x) (leValue K x) := by
  intro b y
  refine ⟨fun h ↦ le_sSup h, fun h ↦ (inf_le_inf_right x (OrderHomClass.mono K h)).trans ?_⟩
  unfold leValue
  rw [map_sSup, sSup_image, iSup₂_inf_eq]
  exact iSup₂_le fun _ h ↦ h

/-- An element b of B is below the value of x ≤ y if and only if the inequality holds below K b. -/
theorem full_iff {K : CompleteLatticeHom B D} {b : B} {x y : D} : b ≤ leValue K x y ↔ K b ⊓ x ≤ y :=
  (gc_map_inf_leValue K x b y).symm

end StageMaps

/-! ### Algebras with a small dense set over a smaller one

Let K be a complete homomorphism from D to C, and let f be a family of elements of C which is dense
in the quotient C/D. Then every c in C is the join of the elements K (c i) ⊓ f i, where c i is the
value of f i ≤ c in D. So an element of C is coded by a family of elements of D with the index set
of f. In the same way a name for a subset of T in C is coded by a function from T × I to D, where I
is the index set of f. If this function agrees with a function which belongs to a smaller algebra B,
then we can decode the latter in every algebra over B which contains the elements f i.
-/

namespace StageMaps
variable {I T : Type u} {A B C D : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

/-- If f is dense in the quotient C/D, then every c is the join of the elements K d ⊓ f i, where d
is the value of f i ≤ c. -/
theorem expand (K : CompleteLatticeHom D C) (f : I → C) (c : C) (h : IsDenseOver K f) :
    c = ⨆ i, K (leValue K (f i) c) ⊓ f i := by
  refine le_antisymm ?_ (iSup_le fun i ↦ (gc_map_inf_leValue K (f i)).l_u_le c)
  rw [← compl_compl (⨆ i, K (leValue K (f i) c) ⊓ f i), le_compl_iff_disjoint_right, disjoint_iff]
  by_contra n
  obtain ⟨i, d, b, l⟩ := h _ n
  have m : d ≤ leValue K (f i) c := full_iff.mpr (l.trans inf_le_left)
  have u : K d ⊓ f i ≤ ⨆ j, K (leValue K (f j) c) ⊓ f j :=
    le_iSup_of_le i (inf_le_inf_right _ (OrderHomClass.mono K m))
  exact b (le_bot_iff.mp ((le_inf u (l.trans inf_le_right)).trans_eq inf_compl_eq_bot))

/-- Let f be dense in the quotient C/D, and let x be compatible with the image of q under a further
homomorphism U. Then x is compatible with the image of some K d ⊓ f i, and the common part is below
the image of q. -/
theorem factor {K : CompleteLatticeHom D C} (U : CompleteLatticeHom C A) {f : I → C}
    (h : IsDenseOver K f) {x : A} {q : C} (n : x ⊓ U q ≠ ⊥) :
    ∃ i d, x ⊓ U (K d ⊓ f i) ≠ ⊥ ∧ x ⊓ U (K d ⊓ f i) ≤ x ⊓ U q := by
  have k : ∃ i, x ⊓ U (K (leValue K (f i) q) ⊓ f i) ≠ ⊥ := by
    by_contra! z
    apply n
    rw [expand K f q h, map_iSup, inf_iSup_eq]
    exact bot_unique (iSup_le fun i ↦ (z i).le)
  obtain ⟨i, e⟩ := k
  exact ⟨i, _, e, inf_le_inf_left _ (OrderHomClass.mono U ((gc_map_inf_leValue K (f i)).l_u_le q))⟩

/-- Let f be dense in the quotient D/B, and let g be dense in the quotient C/D. Then the meets of a
member of f with a member of g are dense in the quotient C/B. -/
theorem IsDenseOver.comp {J : Type u} {L : CompleteLatticeHom B D} {K : CompleteLatticeHom D C}
    {f : I → D} {g : J → C} (h : IsDenseOver L f) (k : IsDenseOver K g) :
    IsDenseOver (K.comp L) (fun i : I × J ↦ K (f i.1) ⊓ g i.2) := by
  intro z n
  obtain ⟨j, d, l, e⟩ := k z n
  obtain ⟨i, b, l', e'⟩ := factor K h ((inf_comm _ _).trans_ne l)
  refine ⟨(i, j), b, ?_⟩
  change K (L b) ⊓ (K (f i) ⊓ g j) ≠ ⊥ ∧ K (L b) ⊓ (K (f i) ⊓ g j) ≤ z
  rw [← inf_assoc, ← map_inf, inf_comm]
  exact ⟨l', e'.trans ((inf_comm _ _).le.trans e)⟩

/-- Let K ∘ L = F ∘ G be a commuting square of complete homomorphisms, L from B to D, K from D to C,
G from B to A and F from A to C. Let a family of elements of A with the index set I be given whose
images are dense in the quotient C/D. If D adds no new subsets of T × I to V^B, then C adds no new
subsets of T to V^A. -/
theorem addsNoSubsets_square (L : CompleteLatticeHom B D) (K : CompleteLatticeHom D C)
    (G : CompleteLatticeHom B A) (F : CompleteLatticeHom A C) (labels : I → A)
    (comm : ∀ b, K (L b) = F (G b)) (dense : IsDenseOver K (F ∘ labels))
    (h : AddsNoSubsets L (T × I)) : AddsNoSubsets F T := by
  intro v c n
  -- We consider the values of the statements "the image of the i-th label is below v y". Below some
  -- nonzero d they agree with the images of a function m to B, which we decode in A.
  obtain ⟨d, l, b, m, e⟩ := h (fun p ↦ leValue K (F (labels p.2)) (v p.1)) _ (projection_ne_bot K n)
  refine ⟨c ⊓ K d, inf_le_left, inf_map_ne_bot K l b, fun y ↦ ⨆ i, G (m (y, i)) ⊓ labels i,
    fun y ↦ ?_⟩
  have w : K d ⊓ v y = K d ⊓ F (⨆ i, G (m (y, i)) ⊓ labels i) := by
    rw [expand K _ (v y) dense, map_iSup, inf_iSup_eq, inf_iSup_eq]
    refine iSup_congr fun i ↦ ?_
    rw [map_inf, ← comm, ← inf_assoc, ← inf_assoc, ← map_inf, ← map_inf]
    exact congrArg (fun x ↦ K x ⊓ F (labels i)) (e (y, i))
  rw [inf_assoc, w, inf_assoc]

end StageMaps

end TreeProperty
