module

public import NoAronszajn.BooleanExtensions.CoherentChoices
public import NoAronszajn.BooleanExtensions.InverseSystems

/-!
# When is an inverse limit good?

A condition of the terminal forcing is a complete Boolean algebra which has the tree property up to
some cardinal. Such algebras will be obtained as inverse limits. In this chapter we say what we need
in order to know that an inverse limit has the tree property.

Recall from BooleanModels/Goodness what we want to know about a regular cardinal d in the extension
by an algebra C. We say that C is *good at d* if either every ordinal below d is countable, or there
is a cardinal a < d for which one of the following is true: a is mapped cofinally into d, or a is
mapped onto every ordinal below d and all trees of height d with levels indexed by a have cofinal
branches. And C is *good up to ξ* if it is good at every regular d ≤ ξ.

Now let C be the inverse limit of a system of stages over B in which every step is as required in
BooleanExtensions/InverseSystems, and let ν be the supremum of the sizes of the stages. When is C
good up to some ξ?

**The idea.** There are two ways to learn something about the inverse limit. The first one leads
through the stages. Since the homomorphisms back to the earlier stages are κ-complete, a statement
about fewer than κ things can be verified at the stages. This settles the cardinals up to κ. The
second way leads through B. Suppose that cofinally many stages are centered over B. Take a filter
F_t on one of them, say on the stage s. It gives us a filter on the inverse limit: a thread belongs
to it if its value at s belongs to F_t. As a nonzero thread is not zero at some of these stages, all
these filters together cover the quotient. So the inverse limit is centered over B by at most ν
filters, and this settles the cardinals above ν.

Let us go through the cases. If d is a regular cardinal below κ, then the stages are good at d. The
value of the statement "C is good at d" can be computed at every stage, and so it is 1. Every step
has a cover of 1 by κ many elements of measure zero. So a generic filter for the limit chooses an
ordinal below κ at every step. Could these ordinals be bounded by some b < κ? Then at some stage an
element whose measure is not zero would be below the join of fewer than κ elements of measure zero,
and this is impossible, since the measure is κ-complete. Hence κ gets a cofinal sequence along the
index set, and it is singular. The cardinals between κ and ν have been collapsed to κ in
BooleanExtensions/InverseSystems.

The cardinal ν⁺ is the first critical case. If ν is not the size of a single stage, then ν is
singular, since there are fewer than κ stages, and we are in the situation of the argument of
Magidor and Shelah. Above ν⁺ things become easier again. If d is collapsed already by B, there is
nothing to prove. If (a,d) is a good pair for B and a > ν, then we apply the theorem on centered
extensions, and if d is the successor of a singular cardinal a, we appeal to Magidor and Shelah once
more. In all critical cases the reason lies in B and not in C. So we ask of B whatever we need, once
and for all, and for *all* extensions of a certain kind. In this way we obtain the definition of a
good singular cardinal, `IsGoodSingular`. It speaks about the inverse limits of extensions which are
centered over B by few filters, and a single such extension is a special case. The advantage is that
we may forget how B was obtained. Later we find such algebras B among the initial segments of the
global iteration.

The upshot is as simple as one could hope. We assume that the sizes of the stages are larger than κ
and do not decrease, and that every stage is good up to ξ. Then the inverse limit is good up to ξ if
B satisfies the condition `ReadyForLimit`, which speaks about B, the sizes and ξ, and not about the
way in which the stages have been found. This is the theorem on inverse limits,
`StageSystem.limit_isStageFor`. We need the theorem in two ways. For the terminal forcing we
shall construct systems by recursion, and at every limit step we have to know that the inverse limit
of what we have so far is good, for otherwise we could not go on. And at the end the inverse limit
of the whole system will be a condition of the terminal forcing.

## Main definitions

* `Centering.CenteredStages`: cofinally many stages of a system are centered over B.
* `IsGoodSingular`: the singular cardinal ν is good in V^B.
* `StageSystem.RequirementAbove`: what is required of B at a regular cardinal d above ν⁺.
* `Centering.limitMap`: the homomorphism from B to the inverse limit.
* `Centering.CenteredStages.limit`: the inverse limit is centered over B by the filters which come
  from cofinally many stages.
* `IsStageFor`: the requirements on a stage.
* `ReadyForLimit`: everything that is required of B at an inverse limit.

## Main results

* `Centering.ofComponents`: an algebra is centered over B if this is true for its images under
  sufficiently many homomorphisms.
* `StageSystem.cofinalVal_limit`: κ gets a cofinal sequence along the index set.
* `StageSystem.limit_centered`: the inverse limit is centered over B by at most ν filters.
* `IsGoodSingular.of_centering`: trees of height ν⁺ in a single extension which is centered by fewer
  than ν filters.
* `StageSystem.good_above_sizes`: a regular d at which B satisfies
  `StageSystem.RequirementAbove` is taken care of, in any extension which is centered over B
  by at most ν filters, if these are κ-complete.
* `StageSystem.limit_isStageFor`: the theorem on inverse limits.
-/

@[expose] public section

open Cardinal Set Order
universe u
noncomputable section

namespace TreeProperty

open InverseLimits

/-! ### Good singular cardinals

Let ν be a singular cardinal. In order to find cofinal branches through trees of height ν⁺ in
extensions of V^B we have to know something about B. The extensions which we consider are inverse
limits. Their stages are centered over B by fewer than ν filters each, but there may be ν many
filters for all stages together. As the reader will remember, the argument of Magidor and Shelah has
to deal with sequences of length cof ν, and so we require in addition that the filters are complete
for such sequences. We begin by saying what it means that cofinally many stages of a system are
centered over B.
-/

/-- Let R be an inverse system, and let K i be complete homomorphisms from B to its stages. They
commute with the system, and the stages r s, for s in Q, are cofinal and centered over B. -/
structure Centering.CenteredStages {B I : Type u} [CompleteBooleanAlgebra B] [SemilatticeSup I]
    {κ : Cardinal.{u}} {D : I → Type u} [∀ i, CompleteBooleanAlgebra (D i)] (R : InverseSystem κ D)
    (K : ∀ i, CompleteLatticeHom B (D i)) (Q : Type u) where
  agrees : ∀ ⦃i j⦄ (e : i ≤ j) b, R.back e (K j b) = K i b
  /-- The indices of the stages which are centered over B. -/
  r : Q → I
  cofinal : ∀ i, ∃ s, i ≤ r s
  /-- The index set of the filters for the stage r s. -/
  T : Q → Type u
  H : ∀ s, Centering B (D (r s)) (T s)
  fixed : ∀ s, (H s).hom = K (r s)

/-- Say that ν is a good singular cardinal in V^B if and only if ν is singular in V and the
following holds, for every κ with cof ν < κ ≤ ν. Let R be any inverse system over B whose
homomorphisms are κ-complete, where cof ν many cofinal stages are centered over B by fewer than ν
filters each, all of them κ-complete. Then in the extension by the inverse limit every tree of
height ν⁺ with levels of size at most ν has a cofinal branch. -/
structure IsGoodSingular (B : Type u) [CompleteBooleanAlgebra B] (ν : Cardinal.{u}) : Prop where
  sing : ν.ord.cof < ν
  branches : ∀ (κ : Cardinal.{u}) (I : Type u) [SemilatticeSup I] (D : I → Type u)
    [∀ i, CompleteBooleanAlgebra (D i)] (R : InverseSystem κ D)
    (K : ∀ i, CompleteLatticeHom B (D i)) (S : Centering.CenteredStages R K (Idx ν.ord.cof)),
    ν.ord.cof < κ → κ ≤ ν → (∀ s, #(S.T s) < ν) → (∀ s, (S.H s).IsComplete κ) →
      treesVal (InverseLimit R) (Idx (succ ν)) (Idx ν) = ⊤

/-! ### Regular cardinals above the sizes

Let d be a regular cardinal above ν⁺. There are three cases. Either d is collapsed already by B. Or
there is a good pair (a,d) for B with a > ν. Or d is the successor of a good singular cardinal a >
ν.
-/

namespace StageSystem

/-- What is required of B at a regular cardinal d above ν⁺. Either B collapses d to a smaller
cardinal. Or there is a cardinal a > ν such that one of the following holds: (a,d) is a good pair
for B; or d is the successor of a, and a is a good singular cardinal of cofinality less than κ. -/
def RequirementAbove (B : Type u) [CompleteBooleanAlgebra B] (κ ν d : Cardinal.{u}) : Prop :=
  (∃ a < d, ontoVal B (Idx a) (Idx d) = ⊤) ∨
    ∃ a > ν, Centering.IsGoodPair B a d ∨ (d = succ a ∧ a.ord.cof < κ ∧ IsGoodSingular B a)

end StageSystem

/-! ### Centered extensions, one component at a time

Let homomorphisms from C to algebras D s be given such that every nonzero element of C has a nonzero
image, and suppose that each D s is centered over B. Then we take the preimages of all these
filters. We use this for products and for inverse limits.
-/

namespace Centering
variable {B C S : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] {D : S → Type u}
    [∀ s, CompleteBooleanAlgebra (D s)] {T : S → Type u} (K : CompleteLatticeHom B C)
    (e : ∀ s, BoundedLatticeHom C (D s)) (H : ∀ s, Centering B (D s) (T s))
    (fixed : ∀ s b, e s (K b) = (H s).hom b) (detect : ∀ x, x ≠ ⊥ → ∃ s, e s x ≠ ⊥)

/-- Let the algebras D s be centered over B by filters with indices in T s. The filters for C are
indexed by the pairs (s,t) with t in T s, and an element x of C belongs to the filter (s,t) if its
image in D s belongs to the filter t. -/
def ofComponents : Centering B C (Σ s, T s) where
  hom := K
  filterValue t x := (H t.1).filterValue t.2 (e t.1 x)
  zero t := by rw [map_bot, (H t.1).zero]
  inf t x y := by rw [map_inf, (H t.1).inf]
  cut t b x := by rw [map_inf, fixed, (H t.1).cut]
  cover x n := by
    obtain ⟨s, h⟩ := detect x n
    obtain ⟨t, v⟩ := (H s).cover _ h
    exact ⟨⟨s, t⟩, v⟩

/-- If the given filters are κ-complete, and if the homomorphisms preserve meets of fewer than κ
elements, then the filters for C are κ-complete. -/
theorem ofComponents_isComplete {κ : Cardinal.{u}}
    (meet : ∀ s (X : Type u), #X < κ → ∀ f : X → C, e s (⨅ x, f x) = ⨅ x, e s (f x))
    (h : ∀ s, (H s).IsComplete κ) : (ofComponents K e H fixed detect).IsComplete κ := by
  intro X _ n t f
  change (H t.1).filterValue t.2 (e t.1 (⨅ x, f x)) = _
  rw [meet t.1 X n]
  exact h t.1 X n t.2 fun x ↦ e t.1 (f x)

end Centering

/-! ### The homomorphism from B to the inverse limit

The homomorphisms from B to the stages commute with the system, so they define a homomorphism from B
to the inverse limit. It is complete, and this has to be verified, since long joins in the inverse
limit are not computed at each coordinate separately.
-/

namespace Centering
variable {B I : Type u} [CompleteBooleanAlgebra B] [SemilatticeSup I] {κ : Cardinal.{u}}
    {D : I → Type u} [∀ i, CompleteBooleanAlgebra (D i)] (R : InverseSystem κ D)
    (K : ∀ i, CompleteLatticeHom B (D i)) (agrees : ∀ ⦃i j⦄ (e : i ≤ j) b, R.back e (K j b) = K i b)

/-- The complete homomorphism from B to the inverse limit which is given by homomorphisms K i to the
stages, if these commute with the system. An element b of B is sent to the thread which consists of
its images in all stages. -/
def limitMap : CompleteLatticeHom B (InverseLimit R) where
  toFun b := ⟨fun i ↦ K i b, fun _ _ e ↦ agrees e b⟩
  map_sSup' s := by
    refine Eq.symm (IsLUB.sSup_eq ⟨?_, fun y h i ↦ (map_sSup (K i) s).trans_le (sSup_le ?_)⟩)
    · rintro _ ⟨b, h, rfl⟩ i
      exact OrderHomClass.mono (K i) (le_sSup h)
    · rintro _ ⟨b, k, rfl⟩
      exact h ⟨b, k, rfl⟩ i
  map_sInf' s := by
    refine Eq.symm (IsGLB.sInf_eq ⟨?_, fun y h i ↦ (le_sInf ?_).trans_eq (map_sInf (K i) s).symm⟩)
    · rintro _ ⟨b, h, rfl⟩ i
      exact OrderHomClass.mono (K i) (sInf_le h)
    · rintro _ ⟨b, k, rfl⟩
      exact h ⟨b, k, rfl⟩ i

end Centering

/-! ### The inverse limit is centered over B

Let the stages r s be centered over B, where s ranges over a set Q and the r s are cofinal. The
filters for the inverse limit are indexed by the pairs of an element s of Q and a filter t for the
stage r s. A thread belongs to this filter if its value at r s belongs to t.
-/

namespace Centering.CenteredStages
variable {B I Q : Type u} [CompleteBooleanAlgebra B] [SemilatticeSup I] {κ : Cardinal.{u}}
    {D : I → Type u} [∀ i, CompleteBooleanAlgebra (D i)] {R : InverseSystem κ D}
    {K : ∀ i, CompleteLatticeHom B (D i)} (S : CenteredStages R K Q)

/-- The inverse limit is centered over B by the filters for the stages r s. They are indexed by the
pairs (s,t) with t in T s, and a thread belongs to the filter (s,t) if its value at r s belongs to
the filter t. -/
def limit : Centering B (InverseLimit R) (Σ s, S.T s) :=
  ofComponents (limitMap R K S.agrees) (fun s ↦ evalAt R (S.r s)) S.H
    (fun s _ ↦ by rw [S.fixed s]; rfl) fun _ ↦ seen_at R S.r S.cofinal

/-- If the filters for all stages r s are κ-complete, then so are those for the inverse limit. -/
theorem limit_isComplete (h : ∀ s, (S.H s).IsComplete κ) : S.limit.IsComplete κ :=
  ofComponents_isComplete _ _ _ _ _ (fun s _ n f ↦ coordinate_meet R n f (S.r s)) h

end Centering.CenteredStages

/-! ### The cardinal κ becomes singular

After every stage there is one with a cover of 1 by κ many elements whose values at the earlier
stage are 0. We lift the members of each cover to threads and take first occurrences. This gives a
name for an ordinal below κ. Suppose that some thread p forces b < κ to be a bound for all these
ordinals. Then p is 0 at every stage i. For the cover which belongs to i has the value 1 at i, but
the first b members of it have the value 0 there, and so has their join, since b < κ.
-/

namespace StageSystem
variable {B J : Type u} [CompleteBooleanAlgebra B] [LinearOrder J] {κ ν : Cardinal.{u}}
    {H : J → Type u} {A : J → Stage B} {R : InverseSystem κ (fun i ↦ (A i).C)}
variable [NoMaxOrder J] (c : Continuous R) (l : AllSteps H A R)
include c l

/-- If every step is as required, then in the extension by the inverse limit the index set is mapped
cofinally into κ. -/
theorem cofinalVal_limit : cofinalVal (InverseLimit R) J κ = ⊤ := by
  choose j e using c.exists_covBy
  choose u full killed using fun i ↦ (l i (j i) (e i)).vanishes
  choose g val using fun i a ↦ evalAt_surjective R c (j i) (u i a)
  refine rangeVal_eq_top (f := fun i ↦ firstPart (g i)) (firstPart_single g) fun b ↦ ?_
  -- Let p be the complement of the value of "some ordinal is at least b". Below p the join of the
  -- g i a, for all a, is the join for a < b.
  let p := (⨆ i, ⨆ a, ⨆ _ : b ≤ a, firstPart (g i) a)ᶜ
  have bound i : p ⊓ ⨆ a, g i a ≤ ⨆ a : Iio b, g i a := by
    rw [← firstPart_sup, inf_iSup_eq]
    refine iSup_le fun a ↦ ?_
    rcases lt_or_ge a b with k | k
    · exact inf_le_right.trans ((firstPart_le _ a).trans (le_iSup (fun a : Iio b ↦ g i a) ⟨a, k⟩))
    · have out : firstPart (g i) a ≤ pᶜ := (compl_compl _).ge.trans'
        (le_iSup_of_le i (le_iSup_of_le a (le_iSup_of_le k le_rfl)))
      exact ((inf_le_inf_left p out).trans inf_compl_eq_bot.le).trans bot_le
  -- At the index i the first of these joins has the value 1, and the second one has the value 0.
  refine compl_eq_bot.mp (le_bot_iff.mp fun i ↦ (?_ : p.val i ≤ ⊥))
  have all : (⨆ a, g i a).val i = ⊤ := by
    rw [← (⨆ a, g i a).property (e i).le]
    refine top_unique ((map_top (R.back (e i).le)).ge.trans (OrderHomClass.mono _ ?_))
    exact (full i).ge.trans (iSup_le fun a ↦ (val i a).ge.trans (le_iSup (g i) a (j i)))
  have none : (⨆ a : Iio b, g i a).val i = ⊥ := by
    rw [coordinate R (mk_predecessors_lt _ b), iSup_eq_bot]
    exact fun a ↦ ((g i a).property (e i).le).symm.trans ((congrArg _ (val i a)).trans (killed i a))
  have v : p.val i ⊓ (⨆ a, g i a).val i ≤ _ := bound i i
  rwa [all, none, inf_top_eq] at v

/-! ### The number of filters

After every index there is a stage which is centered over B by at most as many filters as the size
allows. So the inverse limit is centered over B by at most ν filters, where ν is the supremum of the
sizes.
-/

/-- Let r be a cofinal family of indices. After each r s there is a stage which is centered over B
by at most |H (r s)| filters, all of them κ-complete. -/
theorem exists_centeredStages (v : Agrees A R) {Q : Type u} {r : Q → J}
    (u : ∀ i, ∃ s, i ≤ r s) : ∃ S : Centering.CenteredStages R (fun i ↦ (A i).K) Q,
      ∀ s, #(S.T s) ≤ #(H (r s)) ∧ (S.H s).IsComplete κ := by
  choose j h using fun s ↦ c.exists_covBy (r s)
  choose T F p f q using fun s ↦ (l _ _ (h s)).frame
  exact ⟨⟨v, j, fun i ↦ (u i).imp fun s e ↦ e.trans (h s).le, T, F, f⟩, fun s ↦ ⟨p s, q s⟩⟩

/-- Let ν be an infinite cardinal which is at least the size of the index set and at least the size
of every stage. The inverse limit is centered over B by at most ν filters, all of them κ-complete.
-/
theorem limit_centered (v : Agrees A R) (e : ℵ₀ ≤ ν) (k : #J ≤ ν) (s : ∀ i, #(H i) ≤ ν) :
    ∃ (T : Type u) (F : Centering B (InverseLimit R) T), #T ≤ ν ∧
      F.hom = Centering.limitMap R (fun i ↦ (A i).K) v ∧ F.IsComplete κ := by
  obtain ⟨S, h⟩ := exists_centeredStages c l v (r := id) fun i ↦ ⟨i, le_rfl⟩
  exact ⟨_, S.limit, sigma_bound e k fun i ↦ (h i).1.trans (s i), rfl,
    S.limit_isComplete fun i ↦ (h i).2⟩

end StageSystem

/-! ### A single extension

Let ν be a good singular cardinal in V^B. The definition speaks about inverse limits. We apply it to
a system with a single stage C, which is centered over B by fewer than ν filters.
-/

/-- Let ν be a good singular cardinal in V^B, and let C be centered over B by fewer than ν filters,
which are complete for sequences of length cof ν. Then in V^C every tree of height ν⁺ with levels of
size at most ν has a cofinal branch. -/
theorem IsGoodSingular.of_centering {B C T : Type u} [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C] {ν : Cardinal.{u}} (h : IsGoodSingular B ν) (F : Centering B C T)
    (few : #T < ν) (short : F.IsComplete (succ ν.ord.cof)) :
    treesVal C (Idx (succ ν)) (Idx ν) = ⊤ := by
  have pos : ν.ord.cof ≠ 0 := by simpa using (zero_le.trans_lt h.sing).ne'
  let R : InverseSystem (succ ν.ord.cof) fun _ : PUnit.{u+1} ↦ C := {
    short := mk_punit.trans_lt (lt_succ_iff.mpr (Cardinal.one_le_iff_ne_zero.mpr pos))
    back := fun _ ↦ BoundedLatticeHom.id C
    same := fun _ _ ↦ rfl
    across := fun _ _ _ ↦ rfl
    small := fun _ _ _ _ ↦ rfl }
  let S : Centering.CenteredStages R (fun _ ↦ F.hom) (Idx ν.ord.cof) := {
    agrees := fun _ _ _ _ ↦ rfl
    r := fun _ ↦ ⟨⟩
    cofinal := fun _ ↦ ⟨(mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne pos)).some, le_rfl⟩
    T := fun _ ↦ T
    H := fun _ ↦ F
    fixed := fun _ ↦ rfl }
  -- The algebra C is isomorphic to the inverse limit of this system.
  let e : InverseLimit R ≃o C := {
    toFun := fun x ↦ x.val ⟨⟩
    invFun := fun c ↦ ⟨fun _ ↦ c, fun _ _ _ ↦ rfl⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := ⟨fun h _ ↦ h, fun h ↦ h ⟨⟩⟩ }
  have big := lt_succ (max ℵ₀ (succ ν))
  rw [← treesVal_map (LiftsMatrices.of_complete e.toCompleteLatticeHom e.surjective)
    ((le_max_left _ _).trans big.le) (((mk_ord_toType _).trans_le (le_max_right _ _)).trans_lt big)
    (((mk_ord_toType _).trans_le ((le_succ ν).trans (le_max_right _ _))).trans_lt big)]
  exact (congrArg e (h.branches _ _ _ R _ S (lt_succ _) (succ_le_of_lt h.sing) (fun _ ↦ few)
    fun _ ↦ short)).trans (map_top e)

/-! ### A single cardinal above ν

Let C be centered over B by at most ν filters. We derive that C is good at d from the condition
`StageSystem.RequirementAbove` on B.
-/

/-- Let ν be infinite, and let C be centered over B by at most ν filters, all of them κ-complete. If
B satisfies `StageSystem.RequirementAbove` at d, then C is good at d. -/
theorem StageSystem.good_above_sizes {B C T : Type u} [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C] {d ν κ : Cardinal.{u}} (F : Centering B C T) (q : F.IsComplete κ)
    (l : #T ≤ ν) (i : ℵ₀ ≤ ν) (h : RequirementAbove B κ ν d) : goodVal C d = ⊤ := by
  rcases h with ⟨a, k, e⟩ | ⟨a, w, y | ⟨rfl, c, y⟩⟩
  -- In the first case d is collapsed by B.
  · exact goodVal_of_onto k (rangeVal_up F.hom e)
  -- In the second case (a,d) is a good pair for B.
  · exact goodVal_of_trees y.lt (fun X hX ↦ rangeVal_up F.hom (y.collapse X hX))
      (F.treesVal_eq_top (i.trans w.le) (l.trans_lt w) y)
  -- In the third case d is the successor of a good singular cardinal a.
  exact goodVal_of_trees (lt_succ a)
    (fun X hX ↦ ontoVal_of_le ((lt_succ_iff.mp hX).trans_eq (mk_ord_toType a).symm))
    (y.of_centering F (l.trans_lt w) (q.mono (succ_le_of_lt c)))

/-! ### What is required of a stage, and of the base

In the construction of a system we have to verify two conditions, one on each new stage and one on
the base B whenever we take an inverse limit.
-/

section
open StageMaps StageSystem InverseLimits

/-- The stage C is centered over B by at most |H| filters. -/
def HasFewFilters {B : Type u} [CompleteBooleanAlgebra B] (H : Type u) (C : Stage B) :=
  ∃ (T : Type u) (P : Centering B C.C T), #T ≤ #H ∧ P.hom = C.K

/-- The requirements on a stage X, for a set H and cardinals δ and ξ: it is centered over B by at
most |H| filters, it is good up to ξ, it preserves the regularity of δ, and it is not trivial. -/
structure IsStageFor {B : Type u} [CompleteBooleanAlgebra B] (H : Type u) (δ ξ : Cardinal.{u})
    (X : Stage B) : Prop where
  few : HasFewFilters H X
  good : Goodness.IsGoodUpTo X.C ξ
  regular : PreservesRegular X.C δ
  nontrivial : Nontrivial X.C

/-- An algebra with a homomorphism to a non-trivial algebra is not trivial. -/
theorem nontrivial_of_hom {A C : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra C]
    [Nontrivial C] (F : BoundedLatticeHom A C) : Nontrivial A :=
  ⟨⊤, ⊥, fun e ↦ top_ne_bot ((map_top F).symm.trans ((congrArg F e).trans (map_bot F)))⟩

/-- What is required of B at an inverse limit where the supremum of the sizes is ν: all sizes are
less than ν, the cardinal ν is a good singular cardinal in V^B, and the condition
`StageSystem.RequirementAbove` holds at every regular d with ν⁺ < d ≤ ξ. -/
def ReadyForLimit (B : Type u) [CompleteBooleanAlgebra B] {J : Type u} (H : J → Type u)
    (κ ξ : Cardinal.{u}) : Prop :=
  (∀ i, #(H i) < ⨆ i, #(H i)) ∧ IsGoodSingular B (⨆ i, #(H i)) ∧
    ∀ d, succ (⨆ i, #(H i)) < d → d ≤ ξ → d.IsRegular →
      StageSystem.RequirementAbove B κ (⨆ i, #(H i)) d

/-- Let cardinals be given which do not decrease along J and are smaller than their supremum ν. Then
there is a cofinal sequence in J whose length is the cofinality of ν. -/
theorem exists_cofinal_stages {J : Type u} [LinearOrder J] {H : J → Type u} {ν : Cardinal.{u}}
    (g : Monotone fun i ↦ #(H i)) (s : ∀ i, #(H i) < ν) (e : ν = ⨆ i, #(H i)) (inf : ℵ₀ ≤ ν) :
    ∃ r : Idx ν.ord.cof → J, ∀ i, ∃ s, i ≤ r s := by
  obtain ⟨f, r⟩ := cofinal_list inf
  have m (t : Idx ν.ord.cof) : ∃ i, (f t).toOrd.val.card < #(H i) := by
    apply (lt_ciSup_iff' Cardinal.bddAbove_of_small).mp
    rw [← e]
    exact lt_ord.mp (f t).toOrd.property
  choose j k using m
  refine ⟨j, fun i ↦ ?_⟩
  obtain ⟨t, u⟩ := r (Posets.stage (#(H i)).ord (ord_lt_ord.mpr (s i)))
  have v := Ordinal.card_le_card (Posets.val_lt u).le
  rw [Posets.stage_val, card_ord] at v
  exact ⟨t, le_of_not_gt fun w ↦ (v.trans_lt (k t)).not_ge (g w.le)⟩

end

/-! ### The theorem

We state the theorem in the form in which it will be used. The index set J is any non-empty linear
ordering without a last element; that it has fewer than κ elements is part of the notion of a
system. The cardinal δ has nothing to do with the length of J.
-/

namespace StageSystem
open StageMaps
variable {B J : Type u} [CompleteBooleanAlgebra B] [LinearOrder J] {δ κ ξ : Cardinal.{u}}

/-- The theorem on inverse limits. Let κ be uncountable, let δ < κ, and let a continuous system of
stages over B be given, indexed by a non-empty linear ordering without a last element. Suppose that
every stage and every step is as required, for ξ and for sizes which are larger than κ and do not
decrease, and that B satisfies `ReadyForLimit` for these sizes and ξ. Then the inverse limit is
again as required of a stage, for every set E which is at least as large as all the sizes. -/
theorem limit_isStageFor [Nonempty J] [NoMaxOrder J] (n : ℵ₀ < κ) (hδ : δ < κ)
    {H : J → Type u} (g : Monotone fun i ↦ #(H i)) {A : J → Stage B}
    {R : InverseSystem κ (fun i ↦ (A i).C)} (c : Continuous R) (v : Agrees A R)
    (l : AllSteps H A R)
    (s : ∀ i, IsStageFor (H i) δ ξ (A i)) (big : ∀ i, κ < #(H i)) (x : ReadyForLimit B H κ ξ)
    {E : Type u} (above : ∀ i, #(H i) ≤ #E) :
    IsStageFor E δ ξ ⟨InverseLimit R, Centering.limitMap R (fun i ↦ (A i).K) v⟩ := by
  obtain ⟨small, sing, above'⟩ := x
  -- Let ν be the supremum of the sizes. It is larger than κ.
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ⨆ i, #(H i) := ⟨_, rfl⟩
  rw [← hν] at small sing above'
  have i₀ : J := Classical.arbitrary J
  have wide : κ < ν := (big i₀).trans (small _)
  have lifts (i : J) : LiftsMatrices κ (evalAt R i) :=
    .of_surjective (evalAt_surjective R c i) (evalAt_preservesSmallJoins R i)
  have detect (x : InverseLimit R) (h : ∀ i, evalAt R i x = ⊥) : x = ⊥ := Subtype.ext (funext h)
  -- The filters for all stages together are filters for the inverse limit.
  refine ⟨?_, fun d' k r ↦ ?_,
    .of_components lifts detect n.le hδ.le hδ fun i ↦ (s i).regular, ?_⟩
  · have e := (big i₀).le.trans (above i₀)
    obtain ⟨T, F, h, f, _⟩ := limit_centered c l v (n.le.trans e) (R.short.le.trans e) above
    exact ⟨T, F, h, f⟩
  swap
  · have _ := (s i₀).nontrivial
    exact nontrivial_of_hom (evalAt R i₀)
  -- Below κ the stages are good, and this passes to the inverse limit.
  rcases lt_trichotomy d' κ with t | rfl | t
  · exact goodVal_of_components lifts detect n t fun i ↦ (s i).good d' k r
  -- The cardinal κ gets a cofinal sequence along the index set, which has fewer than κ elements.
  · exact goodVal_of_cofinal R.short (top_unique ((cofinalVal_limit c l).ge.trans
      (rangeVal_mono (mk_ord_toType _).ge)))
  -- The cardinals d with κ < d ≤ ν are collapsed to κ.
  rcases le_or_gt d' ν with s | s
  · exact goodVal_of_onto t (limit_collapses c g l n.le (s.trans_eq hν))
  rcases (succ_le_of_lt s).eq_or_lt with rfl | s
  -- At ν⁺ we use that ν is a good singular cardinal.
  · obtain ⟨r, u⟩ := exists_cofinal_stages g small hν (n.le.trans wide.le)
    obtain ⟨S, q⟩ := exists_centeredStages c l v u
    have cof : ν.ord.cof < κ :=
      (hν ▸ cof_iSup_le fun i ↦ (small i).trans_eq hν).trans_lt R.short
    exact goodVal_of_trees (lt_succ ν)
      (fun X hX ↦ ontoVal_of_le ((lt_succ_iff.mp hX).trans_eq (mk_ord_toType ν).symm))
      (sing.branches κ J _ R _ S cof wide.le (fun s ↦ (q s).1.trans_lt (small _)) fun s ↦ (q s).2)
  -- Above ν⁺ we use that the inverse limit is centered over B by at most ν filters.
  obtain ⟨T, F, z, _, q⟩ := limit_centered c l v (n.le.trans wide.le) (R.short.le.trans wide.le)
    fun i ↦ (small i).le
  exact good_above_sizes F q z (n.le.trans wide.le) (above' d' s k r)

end StageSystem

end TreeProperty
