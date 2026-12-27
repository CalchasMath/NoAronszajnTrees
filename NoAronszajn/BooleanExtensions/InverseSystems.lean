module

public import NoAronszajn.BooleanExtensions.CenteredExtensions
public import NoAronszajn.BooleanModels.InverseLimits

/-!
# Inverse systems, and the cardinals which they collapse

For the terminal forcing we shall have to construct certain complete Boolean algebras, and some of
them are inverse limits. Such limits were defined in BooleanModels/InverseLimits, and here we begin
to study them as extensions of a base. Let B be a complete Boolean algebra and let κ be a cardinal.
We are given a system of complete Boolean algebras X_j, the *stages*, each of which is an extension
of B, where j ranges over a linear ordering with fewer than κ elements. From every stage there are
homomorphisms back to the earlier ones, which are the identity on B. They respect joins of fewer
than κ elements, but not all joins. The elements of the inverse limit are the threads. Which
cardinals does this limit collapse?

The reader should think of supercompact Prikry forcing. Let F be the homomorphism from a stage Y to
the preceding stage X. Then F is a κ-complete measure on Y with values in X: we think of F(y) as the
value of the statement that y has measure one. A thread consists of elements each of which is the
measure of the next one, and in this sense the inverse limit resembles a forcing of Prikry type.
Suppose now that a set H belongs to the step from X to Y, and that the measure F is fine and normal
with respect to H, in the way in which a normal fine measure on P_κ(λ) is fine and normal with
respect to λ. Then we expect that |H| is collapsed to κ. In this chapter we prove that this is so.
We call |H_j| the *size* of the stage X_j, where H_j is the set which belongs to the step from X_j
to its successor; and we show that the limit collapses to κ every cardinal up to the supremum of the
sizes.

**The idea.** Let us say what it means that F is fine and normal. There are elements e_i of Y, for i
in H, and the reader should think of e_i as the statement that i belongs to a set x ⊆ H which is
added by Y. The value of a diagonal union of elements g_i is the join of their values. Taking
a family supported at a single index gives F(e_i) = 1. We assume that in V^Y the set x has
an enumeration of length κ. By fineness every i in H is enumerated, in the
opinion of F. If we have the enumerations for all stages together, they cover H, and since there are
fewer than κ stages, we obtain a map from κ onto H.

What could go wrong? The enumeration of x belongs to V^Y, and we need it in the extension by the
limit. For a fixed ordinal b < κ the statements "i is the b-th element of x", for i in H, form a
disjoint family of elements of Y. We look for a disjoint family of threads with these values at Y.
It is easy to choose a preimage for each member, but the preimages need not be disjoint. At this
point normality helps us. We cut down the i-th preimage to e_i, and we remove from it what it has in
common with the others. By normality this does not change its value.

We do this for one successor map at a time. At later steps the index set may be larger,
so we pad the row with zeros. At limits the entries form threads and disjointness follows
at each coordinate. Thus only the successor maps need satisfy the diagonal union identity.

The upshot is `StageSystem.limit_collapses`: if ν is at most the supremum of the sizes, then
the inverse limit collapses ν to κ.

## Main definitions

* `StageSystem.Stage`: a complete Boolean algebra with a complete homomorphism from B.
* `StageMaps.IsFineNormal`: a measure is fine and normal for a family of elements.
* `StageSystem.Agrees`: the homomorphisms of the system are the identity on B.
* `StageSystem.IsLegalStep`, `StageSystem.AllSteps`: the requirements on a single step of the
  system, and the statement that all steps satisfy them.

## Main results

* `StageMaps.IsFineNormal.exists_lift`: given preimages under a fine normal homomorphism,
  one can make the rows disjoint without changing their images.
* `StageSystem.limit_collapses`: the inverse limit collapses to κ every cardinal up to the
  supremum of the sizes.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u v
noncomputable section

namespace TreeProperty
open InverseLimits

/-! ### Fine and normal measures

We use the diagonal union identity directly. Only individual successor maps need satisfy it.
-/

namespace StageMaps
variable {B C H X : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    {F : BoundedLatticeHom B C} {e : H → B}

/-- The value of a diagonal union is the join of the values. -/
def IsFineNormal (F : BoundedLatticeHom B C) (e : H → B) :=
  ∀ g : H → B, F (⨆ i, e i ⊓ g i) = ⨆ i, F (g i)

/-- Pad the row with zeros to pass to a smaller index set. -/
theorem IsFineNormal.comp_embedding (n : IsFineNormal F e) (u : X ↪ H) :
    IsFineNormal F (e ∘ u) := by
  intro g
  simp only [Function.comp_apply]
  rw [← iSup_extend_bot u.injective (fun i ↦ e (u i) ⊓ g i),
      ← iSup_extend_bot u.injective (fun i ↦ F (g i))]
  refine (congrArg F (iSup_congr ?_)).trans ((n (Function.extend u g ⊥)).trans (iSup_congr ?_))
  all_goals
    intro i
    by_cases k : ∃ x, u x = i
    · obtain ⟨x, rfl⟩ := k
      simp only [u.injective.extend_apply]
    · simp only [Function.extend_apply' _ _ _ k, Pi.bot_apply, inf_bot_eq, map_bot]

/-- Restrict the diagonal identity to a single index. -/
theorem IsFineNormal.fine (n : IsFineNormal F e) (i : H) : F (e i) = ⊤ := by
  let u : PUnit.{u+1} ↪ H := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have h := n.comp_embedding u (fun _ ↦ ⊤)
  simp at h
  exact h

/-- Under a fine normal map, arbitrary preimages of a disjoint row can be made disjoint.
There is no restriction on the size of H. -/
theorem IsFineNormal.exists_lift (n : IsFineNormal F e) {I : Type u}
    {f : I → H → C} (d : IsSingleValued f) (g : I → H → B) (h : ∀ i x, F (g i x) = f i x) :
    ∃ b : I → H → B, IsSingleValued b ∧ ∀ i x, F (b i x) = f i x := by
  -- We cut the preimage g i x down to e x, and we remove the join o i x of the elements e y ⊓ g i y
  -- for y ≠ x. By normality this join has the value ⋁ f i y, for y ≠ x, which is disjoint from f i
  -- x.
  let o i x := ⨆ y, e y ⊓ if y = x then ⊥ else g i y
  have val i x : F (o i x) = ⨆ y, if y = x then ⊥ else f i y :=
    (n _).trans (iSup_congr fun y ↦ by split_ifs <;> simp [h])
  refine ⟨fun i x ↦ e x ⊓ g i x ⊓ (o i x)ᶜ, fun i x y ne ↦ ?_, fun i x ↦ ?_⟩
  · have l : e y ⊓ g i y ≤ o i x := le_iSup_of_le y (by rw [ite_eq_right ne.symm])
    exact disjoint_iff.mp ((disjoint_compl_left (a := o i x)).mono inf_le_right
      (inf_le_left.trans l))
  rw [map_inf, map_inf, n.fine, top_inf_eq, h, map_compl', val]
  refine inf_eq_left.mpr (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_))
  rw [inf_iSup_eq, iSup_eq_bot]
  intro y
  split_ifs with k
  · exact inf_bot_eq _
  · exact d i x y (Ne.symm k)

end StageMaps

/-! ### Stages

A stage is a complete Boolean algebra together with a complete homomorphism from B. We do not ask
that this homomorphism is injective.
-/

namespace StageSystem

/-- A stage over B: a complete Boolean algebra C with a complete homomorphism K from B to C. -/
structure Stage (B : Type u) [CompleteBooleanAlgebra B] where
  C : Type u
  [algebra : CompleteBooleanAlgebra C]
  K : CompleteLatticeHom B C

attribute [instance] Stage.algebra
variable {κ : Cardinal.{u}} {B J : Type u} [CompleteBooleanAlgebra B] [LinearOrder J]
    (A : J → Stage B) (R : InverseSystem κ (fun j ↦ (A j).C))

/-- The homomorphisms of the system R are the identity on B. -/
def Agrees :=
  ∀ ⦃i j : J⦄ (e : i ≤ j) b, R.back e ((A j).K b) = (A i).K b

/-! ### The requirements on the steps

We list the requirements on a homomorphism F from a new stage Y to a stage X. They concern this step
only, so that we can construct a system by recursion without knowing how it will go on.
-/

/-- What is required of a single step: the stage X is followed by the stage Y, and F is the
homomorphism back from Y to X. The set H determines the size of the stage X. The cardinal κ will
become singular in the inverse limit. The reader should think of F as a measure on Y with values in
X, for example of Prikry type. -/
structure IsLegalStep (κ : Cardinal.{u}) (H : Type u) (X Y : Stage B)
    (F : BoundedLatticeHom Y.C X.C) : Prop where
  /-- Y is centered over B by at most |H| filters, and these are κ-complete. -/
  frame : ∃ (T : Type u) (E : Centering B Y.C T), #T ≤ #H ∧ E.hom = Y.K ∧ E.IsComplete κ
  /-- There are κ many elements of Y with join 1, each of which has the value 0. -/
  vanishes : ∃ u : κ.ord.ToType → Y.C, (⨆ a, u a) = ⊤ ∧ ∀ a, F (u a) = ⊥
  /-- F is fine and normal for a family e indexed by H, and the subset of H which is given by e has
  an enumeration of length κ, where u b x is the value of "x is the b-th element". -/
  trace : ∃ e : H → Y.C, StageMaps.IsFineNormal F e ∧
    ∃ u : κ.ord.ToType → H → Y.C, IsSingleValued u ∧ ∀ x, e x ≤ ⨆ b, u b x

/-! ### The collapse in the inverse limit

Now let R be a continuous system of stages without a last index, such that every step is as
required, and suppose that the sizes do not decrease. For every step the enumeration which belongs
to it can be lifted to the inverse limit, by lifting its rows. If we put all
these names for partial functions together, we obtain a map from κ onto the supremum of the sizes.
-/

/-- Every step from an index to its immediate successor is as required. -/
def AllSteps (H : J → Type u) (A : J → Stage B) (R : InverseSystem κ (fun i ↦ (A i).C)) :=
  ∀ i j, ∀ h : i ⋖ j, IsLegalStep κ (H i) (A i) (A j) (R.back h.le)

variable {A R} {ν : Cardinal.{u}} {H : J → Type u}

/-- For every index t there are a stage j after t and a name for a partial function from κ to H t,
in the extension by the inverse limit, such that every x in H t is a value of this function, in the
opinion of the stage t. -/
theorem exists_enumeration [NoMaxOrder J] (c : Continuous R) (g : Monotone fun i ↦ #(H i))
    (l : AllSteps H A R) (t : J) : ∃ (j : J) (e : t ≤ j) (f : Idx κ → H t → InverseLimit R),
      IsSingleValued f ∧ ∀ x, R.back e (⨆ b, (f b x).val j) = ⊤ := by
  obtain ⟨j, h⟩ := c.exists_covBy t
  obtain ⟨e, n, u, d, le⟩ := (l t j h).trace
  -- A later trace is indexed by a set at least as large. Lift at each step separately.
  obtain ⟨f, s, hf⟩ := c.liftRows d fun i k step ji _ one ↦ by
    obtain ⟨a, na, _⟩ := (l i k step).trace
    obtain ⟨v⟩ := g (h.le.trans ji)
    exact (na.comp_embedding v).exists_lift one
  refine ⟨j, h.le, f, s, fun x ↦ top_unique ((n.fine x).ge.trans (OrderHomClass.mono _ ?_))⟩
  exact (le x).trans_eq (iSup_congr fun b ↦ (hf b x).symm)

/-- Let κ be infinite, and let a continuous system without a last index be given, such that every
step is as required and the sizes do not decrease. Then the inverse limit collapses to κ every
cardinal which is at most the supremum of the sizes. -/
theorem limit_collapses [NoMaxOrder J] (c : Continuous R) (g : Monotone fun i ↦ #(H i))
    (l : AllSteps H A R) (inf : ℵ₀ ≤ κ) (b : ν ≤ ⨆ i, #(H i)) :
    ontoVal (InverseLimit R) (Idx κ) (Idx ν) = ⊤ := by
  choose j e f s h using exists_enumeration c g l
  -- We number the elements of every set H t. A pair (t,b) is sent to α if the b-th element which is
  -- enumerated at the step t has the number α.
  have num t : Nonempty (Idx #(H t) ≃ H t) := Cardinal.eq.mp (mk_ord_toType _)
  let number t (x : H t) : Ordinal := ((num t).some.symm x).toOrd.val
  let m (p : J × Idx κ) (α : Idx ν) : InverseLimit R :=
    ⨆ x, ⨆ _ : number p.1 x = α.toOrd.val, f p.1 p.2 x
  have single : IsSingleValued m := fun p α β ne ↦ by
    simp only [m, iSup_inf_eq, inf_iSup_eq, iSup_eq_bot]
    intro x hx y hy
    refine s p.1 p.2 y x fun k ↦ ne ?_
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext (hy.symm.trans (by rw [k, hx])))
  -- There are not more than κ pairs.
  have few : #(J × Idx κ) ≤ #(Idx κ) := by
    rw [mk_prod, mk_ord_toType, lift_id, lift_id]
    exact mul_le_of_le inf R.short.le le_rfl
  refine top_unique ((ontoVal_eq_top single fun α ↦ top_unique fun i ↦ ?_).ge.trans
    (ontoVal_mono few le_rfl))
  -- For every index i there is a later index t at which some element has the number α. In the
  -- opinion of the stage t it is enumerated.
  have _ : Nonempty J := ⟨i⟩
  obtain ⟨t₀, p⟩ := (lt_ciSup_iff bddAbove_of_small).mp
    ((lt_ord.mp α.toOrd.property).trans_le b)
  let t := max i t₀
  have p : α.toOrd.val.card < #(H t) := p.trans_le (g (le_max_right i t₀))
  let x := (num t).some (Posets.stage α.toOrd.val (lt_ord.mpr p))
  have hx : number t x = α.toOrd.val := by simp [number, x]
  have a : R.back (le_max_left i t₀) (R.back (e t) (⨆ b, (f t b x).val (j t))) = ⊤ := by
    rw [h, map_top]
  rw [R.across] at a
  refine a.ge.trans ?_
  rw [← (⨆ q, m q α).property ((le_max_left i t₀).trans (e t))]
  have le b : f t b x ≤ ⨆ q, m q α :=
    (le_iSup₂_of_le (f := fun y _ ↦ f t b y) x hx le_rfl).trans (le_iSup (fun q ↦ m q α) (t, b))
  exact OrderHomClass.mono _ (iSup_le fun b ↦ le b (j t))

end StageSystem

end TreeProperty
