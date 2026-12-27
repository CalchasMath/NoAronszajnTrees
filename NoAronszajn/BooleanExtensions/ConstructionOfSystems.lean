module

public import Mathlib.Order.Interval.Set.InitialSeg
public import NoAronszajn.BooleanExtensions.GoodLimits

/-!
# The construction of an inverse system

The inverse systems which we need for the terminal forcing are constructed by recursion, and we want
to place given old conditions below certain elements of the stages. Two questions have to be
answered. Let D be such an old condition, or more generally a complete Boolean algebra with fewer
than κ elements. Suppose that at some stage Y we have a complete homomorphism from D to Y↾c, for
some element c. In the end we are interested in the inverse limit Λ, and not in Y. Do we also find D
in the inverse limit? And secondly, how do we organize the recursion, in which the stages have to be
constructed together with all the homomorphisms between them?

**The idea.** Let us begin with the first question. There is a homomorphism F from Λ to Y, which
sends a thread to its value at the stage Y. It is onto and respects joins of fewer than κ elements,
but it does not respect all joins. So choose a preimage under F for the image of each element of D.
The preimages need not satisfy the laws which make up a complete homomorphism. But each of these
laws is an equation between elements of Λ, and so it has a Boolean value in Λ, which is sent by F to
the value of the same law in Y, that is, to 1. There are not too many of these laws: the algebra D
has fewer than κ elements, and hence fewer than κ subsets, if κ is a strong limit cardinal.
Therefore the meet y of all these values is still sent to 1. Below y all the laws are true. If we
cut our preimages down to y, we obtain a complete homomorphism from D to Λ↾y.

We need a little more, namely that no new subsets of a certain small set are added, if this is so
for the given homomorphism to Y↾c. This is again a statement with a Boolean value, a meet over all
names for subsets, and there may be far too many names for F. But we know from
BooleanModels/Goodness what to do in this case. By the maximum principle there is one name for which
the value is the least possible, and it suffices to consider this single name. The theorem which we
obtain is called `StageMaps.exists_lifting_below`. For an inverse limit it says: below every thread
whose value at the stage Y is compatible with c there is a nonzero thread y such that D is found in
Λ↾y. In addition we may prescribe the images of fewer than κ elements of D.

The answer to the second question is routine. A *rule* says which stages are allowed at an index i,
and which homomorphisms are allowed for the step from an index to its successor. Suppose that there
is an allowed stage at the beginning, that every allowed stage has an allowed successor, by an
allowed homomorphism, and that the inverse limits of systems which obey the rule are allowed. Then
there is a system which obeys the rule, for every well-ordered index set with fewer than κ elements.
This is `StageSystem.exists_system`. The stages carry in addition an element for every label from a
fixed set S, and all homomorphisms respect the labels. So an element which has been given a label
keeps it during the whole construction.

Only one point in this recursion deserves a comment. When we choose the stage at the index j, we
also choose homomorphisms from this stage to the earlier ones. So it seems that we cannot say what
kind of object is chosen at j before the earlier choices have been made. The way out is to choose
more than we need: at j we choose a stage Y, and for every index i and *every* stage X a function
from Y to X. Afterwards we consider only the functions to the stages which have really been chosen.

Both theorems are used in TerminalForcing/DecidingDenseSets. There the recursion theorem gives us
the runs, and the lifting theorem shows that nothing is lost in the limit which has been achieved at
one of the stages.

## Main definitions

* `StageMaps.liftVal`: the Boolean value of the statement that a given function is a complete
  homomorphism with prescribed values which adds no new subsets of a given set.
* `StageSystem.LabelledStage`: a stage with an element for every label.
* `StageSystem.StageRule`, `StageSystem.ObeysRule`: a rule for the stages and the steps, and the
  systems which obey it.
* `StageSystem.CanBeFollowed`: there is an allowed way to begin, to go on, and to pass to limits.
* `StageSystem.limitStage`: the inverse limit as a labelled stage.

## Main results

* `StageMaps.exists_lifting_below`: the lifting theorem. A small algebra which is found below an
  element of Y is found below elements of Λ, with prescribed images for fewer than κ of its
  elements.
* `exists_diagram`: the recursion for objects together with arrows to the earlier objects.
* `StageSystem.exists_system`: the recursion theorem.
-/

@[expose] public section

open Cardinal Set Order
open scoped Classical
universe u v w
noncomputable section

namespace TreeProperty

/-! ### The value of the statement that a function is a homomorphism

Let A be a complete Boolean algebra, and let w i be elements of A. Consider a function f from A to a
complete Boolean algebra B. We want f to be a complete homomorphism which sends every w i to a given
element g i of B, and we do not want any new subsets of a certain set X. All this has a Boolean
value in B. If A, X and the set of the indices i are small, then this value is natural in the sense
of BooleanModels/Goodness, that is, it is respected by all homomorphisms which lift small matrices,
and in particular by those which preserve small joins and are surjective.
-/

namespace StageMaps
open InverseLimits BV
open scoped BV.ConeAlgebra
variable {κ : Cardinal.{u}} {A B C T X : Type u} [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]

/-- The Boolean value of the conjunction of three statements about f: it respects all joins and
meets of subsets of A, it sends w i to g i for every i, and every name for a subset of X is given by
values of f. -/
def liftVal (w : T → A) (X B : Type u) [CompleteBooleanAlgebra B] (g : T → B) (f : A → B) : B :=
  (⨅ S : Set A, bihimp (f (sSup S)) (⨆ x : S, f x) ⊓ bihimp (f (sInf S)) (⨅ x : S, f x)) ⊓
    (⨅ i, bihimp (f (w i)) (g i)) ⊓ ⨅ s : X → B, ⨆ h : X → A, ⨅ x, bihimp (s x) (f (h x))

/-- The value is 1 if and only if f is a homomorphism as required. -/
theorem liftVal_eq_top_iff {w : T → A} {g : T → B} {f : A → B} : liftVal w X B g f = ⊤ ↔
    ∃ M : CompleteLatticeHom A B, ⇑M = f ∧ (∀ i, M (w i) = g i) ∧ AddsNoSubsets M X := by
  simp only [liftVal, inf_eq_top_iff, iInf_eq_top, bihimp_eq_top]
  constructor
  · rintro ⟨⟨laws, values⟩, names⟩
    let M : CompleteLatticeHom A B := {
      toFun := f
      map_sSup' := fun S ↦ by rw [sSup_image, iSup_subtype']; exact (laws S).1
      map_sInf' := fun S ↦ by rw [sInf_image, iInf_subtype']; exact (laws S).2 }
    exact ⟨M, rfl, values, addsNoSubsets_iff.mpr names⟩
  · rintro ⟨M, rfl, values, names⟩
    refine ⟨⟨fun S ↦ ⟨?_, ?_⟩, values⟩, addsNoSubsets_iff.mp names⟩
    · rw [map_sSup, sSup_image, iSup_subtype']
    · rw [map_sInf, sInf_image, iInf_subtype']

/-- Let κ be an infinite strong limit cardinal, and let A, X and T have fewer than κ elements. Then
the value is respected by homomorphisms which lift matrices of size less than κ. -/
theorem map_liftVal (inf : ℵ₀ ≤ κ) (m : κ.IsStrongLimit) (few : #A < κ) (t : #T < κ) (l : #X < κ)
    (w : T → A) {F : BoundedLatticeHom B C} (h : LiftsMatrices κ F) (g : T → B) (f : A → B) :
    F (liftVal w X B g f) = liftVal w X C (F ∘ g) (F ∘ f) := by
  -- There are fewer than κ subsets of A, and fewer than κ functions from X to A.
  have sets : #(Set A) < κ := by rw [mk_set]; exact m.isStrongPrelimit few
  have maps : #(X → A) < κ := by
    simp only [mk_arrow, lift_id]
    exact strong_power_small inf m few l
  have sub (S : Set A) : #S < κ := (mk_subtype_le _).trans_lt few
  have nat : IsNatural κ (fun B _ f s ↦ ⨆ h : X → A, ⨅ x, bihimp (s x) (f (h x)) :
      MatrixFunction.{u} A X) := fun B C _ _ F h f s ↦ by
    simp only [h.small _ maps, h.small.meet l, map_bihimp, Function.comp_apply]
  rw [liftVal, map_inf, map_inf, h.small.meet sets, h.small.meet t, nat.map_iInf h l f]
  simp only [map_inf, map_bihimp, h.small _ (sub _), h.small.meet (sub _), Function.comp_apply,
    liftVal]

/-! ### The lifting theorem

This is the form in which we use the theorem. We are given a homomorphism L from D to Y↾c and an
element x of Λ whose image is compatible with c. We restrict L to the part z of c which is met by
the image of x, and we lift the elements of its range one by one. Note that L may send nonzero
elements of D to 0; this makes no difference.
-/

/-- The lifting theorem. Let κ be an uncountable strong limit cardinal and a < κ. Let F be a
homomorphism from Λ onto Y which respects joins of fewer than κ elements, and let L be a complete
homomorphism from an algebra D with fewer than κ elements to Y↾c which adds no new subsets of a; it
need not be injective. For fewer than κ elements w i of D let elements v i of Λ be given such that L
sends w i to the image of v i, cut down to c. Then below every x for which F x is compatible with c
there are some y ≠ 0 and a complete homomorphism M from D to Λ↾y which adds no new subsets of a and
which sends every w i to v i, cut down to y. -/
theorem exists_lifting_below (n : ℵ₀ < κ) (st : κ.IsStrongLimit) {a : Cardinal.{u}} (ha : a < κ)
    {D Λ Y T : Type u} [CompleteBooleanAlgebra D] [CompleteBooleanAlgebra Λ]
    [CompleteBooleanAlgebra Y] (few : #D < κ) (t : #T < κ) {F : BoundedLatticeHom Λ Y}
    (on : Function.Surjective F) (sm : PreservesSmallJoins κ F) {c : Y}
    {L : CompleteLatticeHom D ↥(Set.Iic c)} (r : AddsNoSubsets L (Idx a))
    (w : T → D) (v : T → Λ) (tags : ∀ i, L (w i) = ConeAlgebra.restrict c (F (v i))) {x : Λ}
    (meet : F x ⊓ c ≠ ⊥) : ∃ y ≤ x, y ≠ ⊥ ∧ ∃ M : CompleteLatticeHom D ↥(Set.Iic y),
      AddsNoSubsets M (Idx a) ∧ ∀ i, M (w i) = ConeAlgebra.restrict y (v i) := by
  -- Let z be the meet of F x and c. Let G be F, followed by the restriction to Y↾z, and let L' be
  -- L, followed by the restriction from Y↾c to Y↾z.
  let z := F x ⊓ c
  let G := ontoCone F z
  let R := ConeHom.restrictHom (CompleteLatticeHom.id Y) (inf_le_right : z ≤ c)
  have comm (q : Y) : R (ConeAlgebra.restrict c q) = ConeAlgebra.restrict z q :=
    ConeHom.commutes (CompleteLatticeHom.id Y) _ q
  have onto (q : ↥(Iic z)) : ∃ p, G p = q :=
    (on q.val).imp fun p h ↦ (congrArg (ConeAlgebra.restrict z) h).trans (ConeAlgebra.section_eq q)
  -- We lift the values of L' one by one. Let f be the function which we obtain.
  choose f hf using fun d ↦ onto (R (L d))
  have small : #(Idx a) < κ := (mk_ord_toType a).trans_lt ha
  have one : G (liftVal w (Idx a) Λ v f) = ⊤ := by
    rw [map_liftVal n.le st few t small w (.of_surjective onto (sm.cone z)),
      show G ∘ f = R.comp L from funext hf]
    have surj : Function.Surjective R := fun q ↦ ⟨_, (comm q).trans (ConeAlgebra.section_eq q)⟩
    exact liftVal_eq_top_iff.mpr ⟨_, rfl, fun i ↦ (congrArg R (tags i)).trans (comm _),
      (addsNoSubsets_of_surjective surj).comp r⟩
  -- Below the value of the statement that f is as required, f is a homomorphism as required.
  let y := x ⊓ liftVal w (Idx a) Λ v f
  have hy : G y = ⊤ := by
    rw [map_inf, one, inf_top_eq]
    exact ConeAlgebra.full_iff.mpr inf_le_left
  obtain ⟨M, -, values, names⟩ := liftVal_eq_top_iff.mp
    ((map_liftVal n.le st few t small w (.of_complete (ConeAlgebra.restrict y) (ConeAlgebra.onto y))
      v f).symm.trans (ConeAlgebra.full_iff.mpr inf_le_right))
  refine ⟨y, inf_le_left, fun e ↦ meet ?_, M, names, values⟩
  rw [e, map_bot] at hy
  exact (congrArg Subtype.val hy).symm

end StageMaps

/-! ### Objects with arrows to the earlier objects

We want to choose objects A i by recursion along a well-ordering, and at each index j also arrows
from the new object to all earlier objects. As explained in the introduction, we choose at j an
object Y and arrows from Y to all objects X, one for each index i. The arrow to the object at i is
the one which we need.
-/

/-- Recursion for diagrams. Let P be a condition on an object Y at the index j, with arrows F i to
given objects A i, for i < j, where arrows R i k from A k to A i are given as well. Suppose that
there are always such Y and F, provided that the given objects and arrows satisfy the condition at
all indices below j. Then there are objects A i and arrows R i k, for all i and k, which satisfy the
condition at all indices j. (Only the arrows R i k for i < k are of interest.) -/
theorem exists_diagram {I : Type u} [LinearOrder I] [WellFoundedLT I] {O : Type v}
    {Hom : O → O → Type w} [Nonempty O] [∀ X Y, Nonempty (Hom X Y)]
    (P : ∀ (j : I) (A : Iio j → O) (_ : ∀ i k, Hom (A k) (A i)) (Y : O) (_ : ∀ i, Hom Y (A i)),
      Prop)
    (step : ∀ j (A : Iio j → O) (R : ∀ i k, Hom (A k) (A i)),
      (∀ k : Iio j, P k (fun i ↦ A ⟨i, i.2.trans k.2⟩)
        (fun i l ↦ R ⟨i, i.2.trans k.2⟩ ⟨l, l.2.trans k.2⟩) (A k)
        fun i ↦ R ⟨i, i.2.trans k.2⟩ k) → ∃ Y F, P j A R Y F) :
    ∃ (A : I → O) (R : ∀ i k, Hom (A k) (A i)),
      ∀ j, P j (fun i ↦ A i) (fun i k ↦ R i k) (A j) fun i ↦ R i j := by
  let N := Σ Y : O, I → ∀ X : O, Hom Y X
  have _ : Nonempty N := ⟨⟨Classical.arbitrary O, fun _ _ ↦ Classical.arbitrary _⟩⟩
  obtain ⟨g, h⟩ := exists_recursion (Y := fun _ : I ↦ N)
    (fun j x y ↦ P j (fun i ↦ (x i).1) (fun i k ↦ (x k).2 i (x i).1) y.1 fun i ↦ y.2 i (x i).1)
    fun j x a ↦ by
      obtain ⟨Y, F, p⟩ := step j (fun i ↦ (x i).1) (fun i k ↦ (x k).2 i (x i).1) a
      refine ⟨⟨Y, fun i X ↦ if e : ∃ l : i < j, (x ⟨i, l⟩).1 = X then e.2 ▸ F ⟨i, e.1⟩ else
        Classical.arbitrary _⟩, ?_⟩
      convert p using 2 with i
      exact dite_eq_left (⟨i.2, rfl⟩ : ∃ l : i.val < j, (x ⟨i, l⟩).1 = (x i).1)
  exact ⟨fun i ↦ (g i).1, fun i k ↦ (g k).2 i (g i).1, h⟩

/-! ### Rules, and systems which obey a rule

We define labelled stages, rules, and what it means that a system obeys a rule. The inverse limit of
a system which obeys the rule is again a labelled stage: to the label s belongs the thread of the
elements with the label s.
-/

namespace StageSystem
open InverseLimits

/-- A stage over B together with an element for every label s in S. -/
structure LabelledStage (S B : Type u) [CompleteBooleanAlgebra B] extends Stage B where
  tag : S → C

/-- A rule for the construction of a system. The predicate `StageRule.AllowsStage` says which stages
X are allowed at the index i. The predicate `StageRule.AllowsStep` says which homomorphisms F, from
a stage Y at j back to a stage X at i, are allowed as steps. -/
structure StageRule (I S B : Type u) [CompleteBooleanAlgebra B] where
  AllowsStage : I → LabelledStage S B → Prop
  AllowsStep : I → ∀ X Y : LabelledStage S B, BoundedLatticeHom Y.C X.C → Prop

section
variable {κ : Cardinal.{u}} {S B I J : Type u} [CompleteBooleanAlgebra B] [LinearOrder J]
    (P : StageRule I S B) (index : J → I) (A : J → LabelledStage S B)
    (R : InverseSystem κ (fun j ↦ (A j).C))

/-- The homomorphisms of the system are the identity on B and respect the labels. -/
def RespectsLabels : Prop :=
  Agrees (fun j ↦ (A j).toStage) R ∧
    ∀ ⦃i j : J⦄ (e : i ≤ j) s, R.back e ((A j).tag s) = (A i).tag s

/-- Say that the system R with the stages A obeys the rule P if and only if all stages and all steps
are allowed, the homomorphisms are the identity on B and respect the labels, and the system is
continuous. The function `index` says at which index of the rule a stage stands. -/
structure ObeysRule : Prop where
  good : ∀ j, P.AllowsStage (index j) (A j)
  commute : RespectsLabels A R
  step : ∀ ⦃i j : J⦄ (h : i ⋖ j), P.AllowsStep (index i) (A i) (A j) (R.back h.le)
  continuous : InverseLimits.Continuous R

/-- The inverse limit of a system as a labelled stage: to the label s belongs the thread of the
elements with the label s. -/
def limitStage (a : RespectsLabels A R) : LabelledStage S B where
  C := InverseLimit R
  K := Centering.limitMap R (fun i ↦ (A i).K) a.1
  tag s := ⟨fun i ↦ (A i).tag s, fun _ _ e ↦ a.2 e s⟩

variable (κ) in
/-- Say that the rule P can be followed if and only if the following is true. There is an allowed
stage at the first index. Every allowed stage has an allowed successor, by an allowed homomorphism
which is onto, respects joins of fewer than κ elements, is the identity on B and respects the
labels. And the inverse limit of a system which obeys the rule is allowed. -/
structure CanBeFollowed [LinearOrder I] (P : StageRule I S B) : Prop where
  initial : ∀ i, IsMin i → ∃ X, P.AllowsStage i X
  next : ∀ i j, i ⋖ j → ∀ X, P.AllowsStage i X →
    ∃ (Y : LabelledStage S B) (F : BoundedLatticeHom Y.C X.C),
      P.AllowsStage j Y ∧ P.AllowsStep i X Y F ∧ Function.Surjective F ∧ PreservesSmallJoins κ F ∧
        (∀ b, F (Y.K b) = X.K b) ∧ ∀ s, F (Y.tag s) = X.tag s
  limit : ∀ j, IsSuccLimit j → ∀ [Nonempty (Set.Iio j)] (A : Set.Iio j → LabelledStage S B)
    (R : InverseSystem κ (fun i ↦ (A i).C)) (v : ObeysRule P Subtype.val A R),
    P.AllowsStage j (limitStage A R v.commute)

end

/-! ### The next stage

Let stages at the indices below j be given, together with functions from the later to the earlier
ones. We say when a stage Y with functions to all these stages may be used as the next one. If the
given stages form a system which obeys the rule, and if the rule can be followed, then there is such
a stage. If j is the first index, this is part of the hypothesis on the rule. If j is a successor,
we make one step and compose it with the homomorphisms of the system. If j is a limit, we take the
inverse limit.
-/

section
variable {κ : Cardinal.{u}} {I J S B : Type u} [LinearOrder I] [LinearOrder J]
    [CompleteBooleanAlgebra B] {P : StageRule I S B}

/-- Let stages A i be given together with functions R i k from the stage at k to the stage at i. Say
that the stage Y, with functions F i to the given stages, is a next stage at the index j if and only
if the following is true. The stage Y is allowed. Every F i is a homomorphism which respects joins
of fewer than κ elements, is the identity on B and respects the labels, and it is allowed as a step
if j is the successor of i. The functions F i commute with the given ones. And every coherent family
of elements of the given stages is given by an element of Y, which is unique if j is a limit. -/
structure IsNextStage (κ : Cardinal.{u}) (P : StageRule I S B) (index : J → I)
    (A : J → LabelledStage S B) (R : ∀ i k, (A k).C → (A i).C) (j : I) (Y : LabelledStage S B)
    (F : ∀ i, Y.C → (A i).C) : Prop where
  good : P.AllowsStage j Y
  hom : ∀ i, ∃ G : BoundedLatticeHom Y.C (A i).C, (∀ x, G x = F i x) ∧ PreservesSmallJoins κ G ∧
    (∀ b, G (Y.K b) = (A i).K b) ∧ (∀ s, G (Y.tag s) = (A i).tag s) ∧
      (index i ⋖ j → P.AllowsStep (index i) (A i) Y G)
  across : ∀ i k, i < k → ∀ x, R i k (F k x) = F i x
  realizes : ∀ x : ∀ i, (A i).C, (∀ i k, i < k → R i k (x k) = x i) → ∃ y, ∀ i, F i y = x i
  determined : IsSuccLimit j → ∀ x y, (∀ i, F i x = F i y) → x = y

/-- If the stages before j form a system which obeys the rule, and if the rule can be followed, then
there is a next stage at j. -/
theorem exists_nextStage (s : CanBeFollowed κ P) {j : I} {A : Iio j → LabelledStage S B}
    {R : ∀ i k, (A k).C → (A i).C} {T : InverseSystem κ (fun i ↦ (A i).C)}
    (e : ∀ i k (l : i < k) x, T.back l.le x = R i k x) (a : ObeysRule P Subtype.val A T) :
    ∃ Y F, IsNextStage κ P Subtype.val A R j Y F := by
  by_cases m : IsMin j
  · obtain ⟨Y, h⟩ := s.initial j m
    have no (i : Iio j) : False := m.not_lt i.2
    exact ⟨Y, fun i ↦ (no i).elim, h, fun i ↦ (no i).elim, fun i ↦ (no i).elim,
      fun _ _ ↦ ⟨⊥, fun i ↦ (no i).elim⟩, fun l ↦ (l.not_isMin m).elim⟩
  by_cases l : IsSuccPrelimit j
  · have _ : Nonempty (Iio j) := (not_isMin_iff.mp m).elim fun i h ↦ ⟨⟨i, h⟩⟩
    refine ⟨limitStage A T a.commute, fun i x ↦ x.val i, s.limit j ⟨m, l⟩ A T a,
      fun i ↦ ⟨evalAt T i, fun _ ↦ rfl, evalAt_preservesSmallJoins T i, fun _ ↦ rfl, fun _ ↦ rfl,
        fun h ↦ (l _ h).elim⟩, fun i k h x ↦ (e i k h _).symm.trans (x.property h.le),
      fun x h ↦ ⟨⟨x, fun i k l ↦ ?_⟩, fun _ ↦ rfl⟩, fun _ _ _ h ↦ Subtype.ext (funext h)⟩
    rcases l.eq_or_lt with rfl | l
    · exact T.same _ _
    · exact (e i k l _).trans (h i k l)
  obtain ⟨i, h⟩ := not_isSuccPrelimit_iff.mp l
  let u : Iio j := ⟨i, h.lt⟩
  obtain ⟨Y, G, v, w, onto, small, base, tag⟩ := s.next i j h (A u) (a.good u)
  have top (k : Iio j) : k ≤ u := h.le_of_lt k.2
  -- From the new stage Y we go back to the stage at i by the step G, and from there to the earlier
  -- stages.
  refine ⟨Y, fun k x ↦ T.back (top k) (G x), v, fun k ↦ ⟨(T.back (top k)).comp G, fun _ ↦ rfl,
    fun X c f ↦ ?_, fun b ↦ (congrArg _ (base b)).trans (a.commute.1 (top k) b),
    fun s ↦ (congrArg _ (tag s)).trans (a.commute.2 (top k) s), fun d ↦ ?_⟩,
    fun i k l x ↦ (e i k l _).symm.trans (T.across l.le (top k) (G x)), fun x c ↦ ?_,
    fun k ↦ (l k.2).elim⟩
  · change T.back (top k) (G (⨆ i, f i)) = _
    rw [small X c, T.small (top k) X c]
    rfl
  -- For the predecessor itself we obtain the given step.
  · obtain rfl : k = u := Subtype.ext (d.unique_left h)
    rwa [show (T.back (top _)).comp G = G from DFunLike.ext _ _ fun x ↦ T.same _ (G x)]
  · obtain ⟨y, hy⟩ := onto (x u)
    refine ⟨y, fun k ↦ ?_⟩
    rw [hy]
    rcases (top k).eq_or_lt with rfl | l
    · exact T.same _ _
    · exact (e k u l _).trans (c k u l)

/-! ### The recursion theorem

If every stage is a next stage for the earlier ones, then the stages form a system which obeys the
rule. We use this twice, for the indices below a given one during the recursion, and for all indices
at the end.
-/

/-- Let J be well-ordered, with fewer than κ elements, and suppose that for every k in J the stage
at k is a next stage for the stages before k. Then the given functions belong to an inverse system
which obeys the rule. Here J is mapped to the indices of the rule in such a way that successors are
sent to successors and limits to limits. -/
theorem exists_obeysRule [WellFoundedLT J] (n : #J < κ) {index : J → I}
    (cover : ∀ i k, i ⋖ k → index i ⋖ index k)
    (limit : ∀ k, IsSuccLimit k → IsSuccLimit (index k)) {A : J → LabelledStage S B}
    {R : ∀ i k, (A k).C → (A i).C}
    (h : ∀ k, IsNextStage κ P (fun i : Iio k ↦ index i) (fun i ↦ A i) (fun i l ↦ R i l) (index k)
      (A k) fun i ↦ R i k) :
    ∃ T : InverseSystem κ (fun i ↦ (A i).C), (∀ i k (l : i < k) x, T.back l.le x = R i k x) ∧
      ObeysRule P index A T := by
  choose G val small base tag step using fun k ↦ (h k).hom
  let T : InverseSystem κ (fun i ↦ (A i).C) := .ofLT n (fun i k l ↦ G k ⟨i, l⟩)
    (fun i k l p q x ↦ by
      rw [val, val, val]
      exact (h l).across ⟨i, p.trans q⟩ ⟨k, q⟩ p x) fun i k l ↦ small k ⟨i, l⟩
  have back i k (l : i < k) : T.back l.le = G k ⟨i, l⟩ := InverseSystem.ofLT_back ..
  have act i k (l : i < k) x : T.back l.le x = R i k x := by rw [back i k l, val]
  refine ⟨T, act, fun k ↦ (h k).good, ⟨fun i k l b ↦ ?_, fun i k l s ↦ ?_⟩, fun i k l ↦ ?_,
    inferInstance, fun k x c ↦ ?_, fun k l x y c ↦ ?_⟩
  · rcases l.eq_or_lt with rfl | l
    · exact T.same _ _
    · rw [back i k l]
      exact base k ⟨i, l⟩ b
  · rcases l.eq_or_lt with rfl | l
    · exact T.same _ _
    · rw [back i k l]
      exact tag k ⟨i, l⟩ s
  · rw [back i k l.lt]
    exact step k ⟨i, l.lt⟩ (cover i k l)
  · obtain ⟨y, hy⟩ := (h k).realizes x fun i l p ↦ (act _ _ p _).symm.trans (c i l p.le)
    exact ⟨y, fun i ↦ (act _ _ i.2 _).trans (hy i)⟩
  · exact (h k).determined (limit k l) x y fun i ↦
      (act _ _ i.2 _).symm.trans ((c i).trans (act _ _ i.2 _))

/-- The recursion theorem. If the rule P can be followed, and I is a well-ordered index set with
fewer than κ elements, then there is a system with the indices in I which obeys the rule. -/
theorem exists_system [WellFoundedLT I] (n : #I < κ) (P : StageRule I S B)
    (s : CanBeFollowed κ P) : ∃ (A : I → LabelledStage S B)
      (R : InverseSystem κ (fun i ↦ (A i).C)), ObeysRule P id A R := by
  have _ : Nonempty (LabelledStage S B) := ⟨⟨⟨B, .id B⟩, fun _ ↦ ⊥⟩⟩
  have _ (X Y : LabelledStage S B) : Nonempty (X.C → Y.C) := ⟨fun _ ↦ ⊥⟩
  obtain ⟨A, R, h⟩ := exists_diagram (Hom := fun X Y : LabelledStage S B ↦ X.C → Y.C)
    (fun j A R Y F ↦ IsNextStage κ P Subtype.val A R j Y F) fun j A R h ↦ by
      obtain ⟨T, e, a⟩ := exists_obeysRule (index := Subtype.val) (R := R)
        ((mk_subtype_le _).trans_lt n)
        (fun _ _ ↦ (Set.principalSegIio j).apply_covBy_apply_iff.mpr)
        (fun _ ↦ (Set.principalSegIio j).isSuccLimit_apply_iff.mpr) fun k ↦
          ⟨(h k).good, fun i ↦ (h k).hom ⟨i.1, i.2⟩,
            fun i l ↦ (h k).across ⟨i.1, i.2⟩ ⟨l.1, l.2⟩, fun x c ↦
              ((h k).realizes (fun i ↦ x ⟨⟨i, i.2.trans k.2⟩, i.2⟩) fun i l ↦
                c ⟨⟨i, i.2.trans k.2⟩, i.2⟩ ⟨⟨l, l.2.trans k.2⟩, l.2⟩).imp fun y c i ↦ c ⟨i.1, i.2⟩,
            fun l x y c ↦ (h k).determined l x y fun i ↦ c ⟨⟨i, i.2.trans k.2⟩, i.2⟩⟩
      exact exists_nextStage s e a
  obtain ⟨T, -, a⟩ := exists_obeysRule n (fun _ _ ↦ id) (fun _ ↦ id) h
  exact ⟨A, T, a⟩

end

end StageSystem

end TreeProperty
