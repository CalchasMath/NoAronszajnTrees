module

public import NoAronszajn.BooleanModels.TheBooleanUniverse

/-!
# The axioms of ZFC

Let κ be a cardinal, and let B be a complete Boolean algebra such that it has the Boolean value 1
that κ is inaccessible. In BooleanModels/TheBooleanUniverse we defined for every ultrafilter U on B
the model of all sets of rank less than κ. In this chapter we show that it satisfies ZFC
(`model_zfc`).

**The idea.** From the point of view of V^B the model is V_κ, and it is well known that V_κ is a
model of ZFC if κ is inaccessible. What can one say about the proof? All axioms except Replacement
are easy: for a set x of rank less than κ one writes down a name for the union of x or for its power
set, and one sees that the rank of this name is again less than κ. By the rules of the last chapter
it suffices to consider such x. The axiom of Choice is a little more interesting. The elements of
the elements of x are given by a list of names, which we can well-order in V. We choose from every
element of x the first name on the list which belongs to it.

For Replacement we need that every set of the model has size less than κ in V^B. In terms of names
this says that locally every set is covered by a list of fewer than κ names (`exists_covering`). We
prove it by induction on the rank. Suppose that all sets of rank less than p are covered by such
lists, for all p < o. Since κ is regular, these lists can be united to one list of fewer than κ
names. A set of rank less than o is given by the values with which the names on the list belong to
it, and by assumption fewer than κ functions from the list to B suffice. Now let F be a function on
x, defined by a formula. We cover x by a list of fewer than κ names f i, and for each of them we
choose a name g i for its image. Then the names g i form a set which contains all values of F.

At the beginning of the chapter we introduce the canonical names of ordinals. The ordinals of V
below κ are ordinals of the model. But the model may have other ordinals, for instance mixtures of
them.

## Main definitions

* `check`, `ordIn`: the canonical name of an ordinal of V, and the element of the model with this
  name.
* `coverVal`: the Boolean value of the statement that the first m names on a list cover the names of
  rank less than o.

## Main results

* `forall_lt`: a statement about all elements of an ordinal o of V need only be proved for the
  ordinals p < o of V.
* `exists_union`, `exists_power`, `exists_selector`, `exists_images`: the axioms of Union, Power
  Set, Choice and Replacement.
* `exists_covering`: the sets of rank less than o are covered by a list of fewer than κ names.
* `model_zfc`: the model satisfies ZFC.
-/

@[expose] public section

open Cardinal Order TauCeti.Forcing Set
open scoped Classical Ordinal
universe u
noncomputable section

namespace TreeProperty

namespace BV
open TauCeti.Forcing.BName NoAronszajn

section
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}} {U : Ultra B}
  {S : (U : Ultra B) → Model κ U → Prop} [k : IsHeight κ B] {o p q : Ordinal.{u}}

/-! ### Canonical names of ordinals

The canonical name of o is the name of the set of the canonical names of all p < o. In the model the
ordinals of V below κ are ordered by the relation ∈ as they are in V.
-/

/-- The canonical name of the ordinal o < κ. -/
def check (o : Ordinal.{u}) : Names κ B := family (fun i : o.ToType ↦ check i) ⊤
termination_by o
decreasing_by exact i.toOrd.2

/-- The ordinal o of V as an element of the model. -/
abbrev ordIn (κ : Cardinal.{u}) (U : Ultra B) [IsHeight κ B] (o : Ordinal.{u}) : Model κ U :=
  obj U (check o)

omit k in
/-- An ordinal less than κ has fewer than κ elements. -/
theorem mk_toType_lt (h : o < κ.ord) : #o.ToType < κ := by
  rw [mk_toType]
  exact lt_ord.mp h

/-- The height κ is a limit ordinal. -/
theorem isSuccLimit_height (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B]
    [k : IsHeight κ B] : IsSuccLimit κ.ord := isSuccLimit_ord k.large.le

/-- If p < o < κ, then p ∈ o in the model. -/
theorem ordIn_mem (h : o < κ.ord) (l : p < o) : Mem (ordIn κ U p) (ordIn κ U o) := by
  have e : ((Ordinal.ToType.mk ⟨p, l⟩ : o.ToType) : Ordinal.{u}) = p := by simp
  have m := mem_family (U := U) (mk_toType_lt h) (f := fun i : o.ToType ↦ check (κ := κ) i) (w := ⊤)
    (Ordinal.ToType.mk ⟨p, l⟩) U.top_mem
  rw [e] at m
  rw [ordIn, ordIn, check.eq_def o]
  exact m

/-- A statement which has a Boolean value is true for all elements of o if it is true for the
ordinals p < o of V. -/
theorem forall_lt (h : o < κ.ord) (c : ∀ p < o, ∀ V, S V (ordIn κ V p)) {z : Model κ U}
    (m : Mem z (ordIn κ U o)) (v : ∀ y, HasValue fun U ↦ S U (obj U y) := by has_value) :
    S U z := by
  rw [ordIn, check] at m
  exact forall_family (mk_toType_lt h) (fun i V _ ↦ c i i.toOrd.2 V) m v

/-- For ordinals o and p of V below κ we have p ∈ o in the model if and only if p < o. -/
theorem ordIn_mem_iff (h : o < κ.ord) (l : p < κ.ord) :
    Mem (ordIn κ U p) (ordIn κ U o) ↔ p < o := by
  refine ⟨fun m ↦ by_contra fun le ↦ not_mem_self _ (?_ : Mem (ordIn κ U p) (ordIn κ U p)),
    ordIn_mem h⟩
  have sub : ∀ z, Mem z (ordIn κ U o) → Mem z (ordIn κ U p) := by
    intro z m
    apply forall_lt h ?_ m
    exact fun q hq V ↦ ordIn_mem l (hq.trans_le (not_lt.mp le))
  exact sub _ m

/-- Different ordinals of V below κ are different in the model. -/
theorem ordIn_injective (h : o < κ.ord) (l : p < κ.ord) (e : ordIn κ U p = ordIn κ U o) :
    p = o := by
  rcases lt_trichotomy p o with a | a | a
  · exact (not_mem_self _ (e ▸ ordIn_mem h a)).elim
  · exact a
  exact (not_mem_self _ (e ▸ ordIn_mem l a)).elim

/-- If z ∈ p and p ≤ q, then z ∈ q. -/
theorem ordIn_mono (h : p ≤ q) (l : q < κ.ord) {z : Model κ U} (m : Mem z (ordIn κ U p)) :
    Mem z (ordIn κ U q) := by
  apply forall_lt (h.trans_lt l) ?_ m
  exact fun r hr V ↦ ordIn_mem l (hr.trans_le h)

/-- The elements of p + 1 are the elements of p and p itself. -/
theorem mem_ordIn_succ (h : succ p < κ.ord) (z : Model κ U) :
    Mem z (ordIn κ U (succ p)) ↔ Mem z (ordIn κ U p) ∨ z = ordIn κ U p := by
  constructor
  · intro m
    apply forall_lt h ?_ m
    intro q hq V
    rcases (lt_succ_iff.mp hq).lt_or_eq with l | rfl
    · exact .inl (ordIn_mem ((lt_succ p).trans h) l)
    exact .inr rfl
  rintro (m | rfl)
  · exact ordIn_mono (le_succ p) h m
  exact ordIn_mem h (lt_succ p)

/-! ### Unions and power sets

It suffices to consider a set x with a name of rank less than κ. We write down the names which we
need. Their ranks are less than κ, since κ is a limit ordinal.
-/

/-- (Union) For every x there is a set which contains all elements of elements of x. -/
theorem exists_union (x : Model κ U) : ∃ A : Model κ U, ∀ y z, Mem z y → Mem y x → Mem z A := by
  apply forall_of_rank ?_ x
  intro x r V
  let A : BName.{u, u} B := .mk (Σ i, (x.child i).Index) (fun p ↦ (x.child p.1).child p.2) ⊤
  have small : A.rank < κ.ord := lt_of_le_of_lt (rank_le_iff.mpr fun p ↦
    (rank_child_lt (x.child p.1) p.2).trans (rank_child_lt x p.1)) r
  refine ⟨obj V ⟨A, .of_rank small⟩, fun y z m h ↦ ?_⟩
  revert z
  apply forall_mem ?_ h
  intro i W _ z m
  apply forall_mem ?_ m
  exact fun j W _ ↦ child_mem (x := ⟨A, .of_rank small⟩) (i := ⟨i, j⟩) W.top_mem

/-- (Power Set) For every x there is a set to which all subsets of x belong. -/
theorem exists_power (x : Model κ U) :
    ∃ A : Model κ U, ∀ z, (∀ u, Mem u z → Mem u x) → Mem z A := by
  apply forall_of_rank ?_ x
  intro x r V
  let A : BName.{u, u} B := .mk (x.Index → B) (fun w ↦ .mk x.Index x.child w) ⊤
  have small : A.rank < κ.ord := lt_of_le_of_lt (rank_le_iff.mpr fun w ↦ lt_succ_of_le
    (rank_le_iff.mpr fun i ↦ rank_child_lt x i)) ((isSuccLimit_height κ B).succ_lt r)
  let A' : Names κ B := ⟨A, .of_rank small⟩
  refine ⟨obj V A', fun z sub ↦ ?_⟩
  obtain ⟨z, rfl⟩ := obj_surjective z
  -- A subset z of x is given by the values with which the children of x belong to z.
  let w (i : x.Index) := memVal (x.child i) z.1
  have e : obj V z = obj V (child A' w) := by
    refine ext fun y ↦ ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · have hy := sub y m
      clear sub
      revert m
      apply forall_mem (x := ⟨x, .of_rank r⟩) ?_ hy
      exact fun i W _ m ↦ child_mem (x := child A' w) (i := i) (obj_mem.mp m)
    apply forall_mem (x := child A' w) ?_ m
    exact fun i W m ↦ obj_mem.mpr m
  exact e ▸ child_mem (x := A') (i := w) V.top_mem

/-! ### The axiom of Choice

We prove Choice in Zermelo's form. Let x be a set of nonempty, pairwise disjoint sets, and let c j
be the names which are given for the elements of the elements of x. We well-order the indices j. We
keep c j if there is no i < j such that c i and c j belong to the same element of x.
-/

/-- (Choice) If the elements of x are nonempty and pairwise disjoint, then some set has exactly one
element in common with every element of x. -/
theorem exists_selector (x : Model κ U) (inh : ∀ y, Mem y x → ∃ z, Mem z y)
    (dis : ∀ y z, Mem y x → Mem z x → (∃ t, Mem t y ∧ Mem t z) → y = z) :
    ∃ A : Model κ U, ∀ y, Mem y x → ∃! z, Mem z A ∧ Mem z y := by
  revert inh dis
  apply forall_of_rank ?_ x (fun _ ↦ by unfold ExistsUnique; has_value)
  intro x r V inh dis
  let x' : Names κ B := ⟨x, .of_rank r⟩
  let H (U : Ultra B) : Prop := (∀ y, Mem y (obj U x') → ∃ z, Mem z y) ∧
    ∀ y z, Mem y (obj U x') → Mem z (obj U x') → (∃ t, Mem t y ∧ Mem t z) → y = z
  have hH : HasValue H := by has_value
  let J := Σ i, (x.child i).Index
  let _ : LinearOrder J := linearOrderOfSTO WellOrderingRel
  have _ : WellFoundedLT J := WellOrderingRel.isWellOrder.wf
  let c (j : J) : Names κ B := child (child x' j.1) j.2
  let E (U : Ultra B) (i j : J) : Prop :=
    ∃ y, Mem y (obj U x') ∧ Mem (obj U (c i)) y ∧ Mem (obj U (c j)) y
  have hE (i j : J) : HasValue fun U ↦ E U i j := by has_value
  let w (j : J) : B := val (fun U ↦ E U j j) ⊓ ⨅ i : Iio j, (val fun U ↦ E U i j)ᶜ
  let A : BName.{u, u} B := .mk J (fun j ↦ (c j).1) w
  have small : A.rank < κ.ord := lt_of_le_of_lt (rank_le_iff.mpr fun j ↦
    (rank_child_lt (x.child j.1) j.2).trans (rank_child_lt x j.1)) r
  let A' : Names κ B := ⟨A, .of_rank small⟩
  have first {U : Ultra B} {i j : J} (l : i < j) (hj : w j ∈ U) : ¬E U i j := fun e ↦
    Ultra.compl_mem.mp (U.up (iInf_le _ (⟨i, l⟩ : Iio j)) (Ultra.inf_mem.mp hj).2)
      ((hE _ _).val_mem.mpr e)
  refine ⟨obj V A', fun y hy ↦ existsUnique_of_exists_of_unique ?_ ?_⟩
  -- Let y be the i-th child of x. We take the first name c j which belongs to y.
  · have h : H V := ⟨inh, dis⟩
    clear inh dis
    revert h
    apply forall_mem ?_ hy
    intro i V m h
    let y := child x' i
    have hy : Mem (obj V y) (obj V x') := child_mem m
    have some : (⨆ j, memVal (c j).1 y.1) ∈ V := by
      obtain ⟨z, hz⟩ := h.1 _ hy
      apply forall_mem (S := fun U _ ↦ (⨆ j, memVal (c j).1 y.1) ∈ U) ?_ hz
      exact fun j V l ↦ V.up (le_iSup_of_le ⟨i, j⟩ le_rfl) (obj_mem.mp (child_mem (x := y) l))
    rw [← firstPart_sup] at some
    have hy : Mem (obj V y) (obj V x') ∧ H V := ⟨hy, h⟩
    clear m h
    revert hy
    apply by_cases_iSup ?_ some
    intro j V l hy
    have hj := obj_mem.mpr (V.up (firstPart_le _ j) l)
    refine ⟨obj V (c j), child_mem (x := A') (i := j) (Ultra.inf_mem.mpr
      ⟨(hE _ _).val_mem.mpr ⟨_, hy.1, hj, hj⟩, ?_⟩), hj⟩
    refine iInf_mem (H := fun U ↦ (Mem (obj U y) (obj U x') ∧ H U) ∧
      firstPart (fun j ↦ memVal (c j).1 y.1) j ∈ U) (fun i V h ↦ ?_) ⟨hy, l⟩
    refine Ultra.compl_mem.mpr fun e ↦ ?_
    obtain ⟨z, hz, hi, hj⟩ := (hE _ _).val_mem.mp e
    have e := h.1.2.2 _ _ hz h.1.1 ⟨_, hj, obj_mem.mpr (V.up (firstPart_le _ j) h.2)⟩
    exact Ultra.compl_mem.mp (V.up (firstPart_le_compl _ i.2) h.2) (obj_mem.mp (e ▸ hi))
  -- Two different names c i and c j which belong to the same y are not both kept.
  clear inh dis
  obtain ⟨y, rfl⟩ := obj_surjective y
  rintro z z' ⟨hz, m⟩ ⟨hz', m'⟩
  revert z' hy m
  apply forall_mem (x := A') ?_ hz
  intro (i : J) V l hy z' m hz' m'
  revert hy m l m'
  apply forall_mem (x := A') ?_ hz'
  intro (j : J) V l' l hy m m'
  rcases lt_trichotomy i j with t | t | t
  · exact (first t l' ⟨_, hy, m, m'⟩).elim
  · exact t ▸ rfl
  exact (first t l ⟨_, hy, m', m⟩).elim

/-! ### Lists of names on the pieces of a partition

Let the elements c t have the join b, and suppose that we have a list of names for each t. We can
glue these lists together: we make the c t disjoint and take mixtures.
-/

/-- For every t let c t be an element of B and f t a list of names. There are elements d t ≤ c t
with the same join as the c t and one list g such that, for all t, the lists g and f t are equal as
far as d t holds. -/
theorem exists_glued {T : Type u} {J : Sort*} (c : T → B) (f : T → J → Names κ B) :
    ∃ g : J → Names κ B, ∃ d : T → B, (⨆ t, d t) = ⨆ t, c t ∧ (∀ t, d t ≤ c t) ∧
      ∀ t (U : Ultra B), d t ∈ U → ∀ j, obj U (g j) = obj U (f t j) := by
  obtain ⟨d, le, sup, dis⟩ := exists_disjoint_refinement c
  have dis : Pairwise (Function.onFun Disjoint d) := fun s t n ↦ disjoint_iff.mpr (dis s t n)
  exact ⟨fun j ↦ ⟨mix d fun t ↦ (f t j).1, .mix (height_pos (B := B)) _ _ dis fun t ↦ (f t j).2⟩,
    d, sup, le, fun t U h j ↦ obj_eq.mpr (U.up (le_eqVal_mix_of_pairwise_disjoint dis t) h)⟩

/-! ### Covering by lists of names

In V^B every set of size less than κ has fewer than κ subsets. We show that the names of rank less
than o are covered by one list f of names, in the following sense: with Boolean value 1 there is m <
κ such that every name of rank less than o is equal to one of the first m names on the list.
-/

/-- The Boolean value of "every name of rank less than o is equal to one of the first m names on the
list f". -/
def coverVal (o : Ordinal.{u}) (f : Idx κ → Names κ B) (m : Idx κ) : B :=
  ⨅ z : {z : Names κ B // z.1.rank < o}, ⨆ i : Iio m, eqVal z.1.1 (f i.1).1

omit k in
/-- In particular z is equal to one of these names, if the rank of z is less than o. -/
theorem coverVal_le {f : Idx κ → Names κ B} {m : Idx κ} (z : Names κ B) (h : z.1.rank < o) :
    coverVal o f m ≤ ⨆ i : Iio m, eqVal z.1 (f i.1).1 :=
  iInf_le_of_le ⟨z, h⟩ le_rfl

/-- For every o < κ there is a list f of names such that, with Boolean value 1, fewer than κ names
on the list suffice for all sets of rank less than o. -/
theorem exists_covering (h : o < κ.ord) :
    ∃ f : Idx κ → Names κ B, (⨆ m, coverVal o f m) = ⊤ := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    -- By the induction hypothesis there are such lists f p for all p < o. Since κ is regular, one
    -- bound m is enough for all of them.
    choose f hf using fun p : o.ToType ↦ ih p p.toOrd.2 (p.toOrd.2.trans h)
    have size := mk_toType_lt h
    have bound := k.regular.exists_uniform_bound size (fun p m ↦ coverVal p (f p) m)
      fun p m n l ↦ iInf_mono fun z ↦ iSup_le fun i ↦ le_iSup_of_le ⟨i.1, i.2.trans_le l⟩ le_rfl
    simp only [hf, top_himp] at bound
    -- Let X be the set of all pairs (p,i) with p < o and i < m, and let F (p,i) be the name f p i.
    -- A set of names F x is given by a function from X to B. Since X has size less than κ, fewer
    -- than κ functions suffice. So, for given m, i and a list e of functions with indices y < i, we
    -- consider the list of the sets which are given by the functions e y.
    let X (m : Idx κ) := o.ToType × Iio m
    have sX (m) : #(X m) < κ :=
      prod_small k.large.le size (mk_predecessors_lt κ m)
    let F (m : Idx κ) (x : X m) : Names κ B := f x.1 x.2.1
    let T := Σ (m : Idx κ) (i : Idx κ), Iio i → X m → B
    let c (t : T) : B := (⨅ p : o.ToType, coverVal p (f p) t.1) ⊓ ⨅ g : X t.1 → B, ⨆ y, ⨅ x,
      bihimp (g x) (t.2.2 y x)
    let g (t : T) (j : Idx κ) : Names κ B :=
      if h : j < t.2.1 then family (F t.1) (t.2.2 ⟨j, h⟩) else check 0
    have full : ⨆ t, c t = ⊤ := by
      simp only [T, iSup_sigma, c, ← inf_iSup_eq]
      refine Eq.trans (iSup_congr fun m ↦ ?_) bound
      rw [show (⨆ i, ⨆ h : Iio i → X m → B, ⨅ g : X m → B, ⨆ y, ⨅ x, bihimp (g x) (h y x)) = ⊤
        from k.few _ (sX m), inf_top_eq]
    -- We glue these lists together, for all t = (m,i,e).
    obtain ⟨g', d, eq, le, all⟩ := exists_glued c g
    refine ⟨g', top_unique ?_⟩
    rw [← full, ← eq]
    refine iSup_le fun t ↦ le_iSup_of_le t.2.1 (le_iInf fun ⟨z, hz⟩ ↦ ?_)
    -- Let z have rank less than o. We take the function e y which agrees with z on the names F x.
    refine (le_inf le_rfl ((le t).trans (inf_le_right.trans (iInf_le _ fun x ↦
      memVal (F t.1 x).1 z.1)))).trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun y ↦ le_iSup_of_le y (le_iff_ultra.mpr fun V m ↦ ?_)
    refine obj_eq.mp (Eq.trans ?_ (all t V (Ultra.inf_mem.mp m).1 y).symm)
    rw [show g t y = family (F t.1) (t.2.2 y) from dite_eq_left y.2]
    -- Claim. If V contains the element v, then z is equal to the set given by e y.
    let v : B := d t ⊓ ⨅ x, bihimp (memVal (F t.1 x).1 z.1) (t.2.2 y x)
    have same {W : Ultra B} (h : v ∈ W) (x) : Mem (obj W (F t.1 x)) (obj W z) ↔ t.2.2 y x ∈ W :=
      obj_mem.trans (Ultra.iff_mem.mp (W.up (inf_le_right.trans (iInf_le _ x)) h))
    change v ∈ V at m
    refine ext fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    -- Every element of z has a rank smaller than that of z, and so it is equal to some F x.
    · revert m
      apply forall_mem ?_ hu
      intro i W hi m
      let p : o.ToType := Ordinal.ToType.mk ⟨_, hz⟩
      have hp : z.1.rank = p := by simp [p]
      have some := W.up ((inf_le_left.trans ((le t).trans (inf_le_left.trans (iInf_le _ p)))).trans
        (coverVal_le (child z i) (hp ▸ rank_child_lt z.1 i))) m
      revert hi m
      apply by_cases_iSup ?_ some
      intro j W' e hi m
      have e : obj W' (child z i) = obj W' (F t.1 (p, j)) := obj_eq.mpr e
      rw [e]
      exact mem_family (sX _) (f := F t.1) _ ((same m _).mp (e ▸ child_mem hi))
    revert m
    apply forall_family (sX _) ?_ hu
    exact fun x W m h ↦ (same h _).mpr m

/-! ### Replacement

Let R be a relation which is a function on x. We cover the elements of x by a list of fewer than κ
names f i. For every i we choose a name g i for the image of f i. The names g i form a set.
-/

/-- (Replacement) Let R be a relation which has a Boolean value for all names. If for every y ∈ x
there is exactly one z with R y z, then these z belong to a common set. -/
theorem exists_images {R : (U : Ultra B) → Model κ U → Model κ U → Prop}
    (hR : ∀ x y, HasValue fun U ↦ R U (obj U x) (obj U y)) (x : Model κ U)
    (h : ∀ y, Mem y x → ∃! z, R U y z) :
    ∃ A : Model κ U, ∀ y, Mem y x → ∃ z, Mem z A ∧ R U y z := by
  replace h := fun y m ↦ (h y m).exists
  revert h
  apply forall_of_rank ?_ x
  intro x r V h
  let x' : Names κ B := ⟨x, .of_rank r⟩
  obtain ⟨f, hf⟩ := exists_covering (B := B) r
  choose g hg using fun i ↦ exists_name (hR (f i))
  revert h
  apply by_cases_iSup ?_ (V.up hf.ge V.top_mem)
  intro m V c h
  have size : #(Iio m) < κ := mk_predecessors_lt κ m
  refine ⟨obj V (family (fun i : Iio m ↦ g i.1) ⊤), fun y hy ↦ ?_⟩
  have a := h y hy
  clear h
  revert c a
  apply forall_mem (x := x') ?_ hy
  intro i W _ c a
  revert a
  apply by_cases_iSup ?_ (W.up (coverVal_le (child x' i) (rank_child_lt x i)) c)
  intro j W e a
  have e : obj W (child x' i) = obj W (f j) := obj_eq.mpr e
  rw [e] at a ⊢
  exact ⟨_, mem_family size (f := fun i : Iio m ↦ g i.1) _ W.top_mem, hg _ _ a⟩

/-! ### The theorem

So far we have only found sets which contain all elements which we want. By Separation we obtain the
sets which contain exactly these elements, as they are required in the statement.
-/

omit k in
/-- Let S be a statement which has a Boolean value for all names. If some set contains all elements
for which S is true, then these elements form a set. -/
theorem exists_set {S : (U : Ultra B) → Model κ U → Prop}
    (h : ∃ A : Model κ U, ∀ y, S U y → Mem y A)
    (v : ∀ y, HasValue fun U ↦ S U (obj U y) := by has_value) :
    ∃ A : Model κ U, ∀ y, Mem y A ↔ S U y := by
  obtain ⟨A, h⟩ := h
  obtain ⟨A, rfl⟩ := obj_surjective A
  obtain ⟨C, hC⟩ := exists_sep A v
  exact ⟨_, fun y ↦ (hC U y).trans (and_iff_right_of_imp (h y))⟩

/-- The name of the unordered pair {x,y}. -/
def unordered (x y : Names κ B) : Names κ B :=
  family (fun i : ULift.{u} Bool ↦ if i.down then x else y) ⊤

/-- In every model the elements of this set are x and y. -/
theorem mem_unordered (x y : Names κ B) (z : Model κ U) :
    Mem z (obj U (unordered x y)) ↔ z = obj U x ∨ z = obj U y := by
  have size : #(ULift.{u} Bool) < κ := (mk_lt_aleph0 _).trans k.large
  refine ⟨fun m ↦ ?_, ?_⟩
  · apply forall_family size ?_ m
    rintro ⟨_ | _⟩ V -
    · exact .inr rfl
    exact .inl rfl
  rintro (rfl | rfl)
  · exact mem_family size (f := fun i ↦ if i.down then x else y) ⟨true⟩ U.top_mem
  exact mem_family size (f := fun i ↦ if i.down then x else y) ⟨false⟩ U.top_mem

omit k in
/-- The parameters of a formula have names. -/
theorem exists_names {n : ℕ} (v : Fin n → Model κ U) :
    ∃ x : Fin n → Names κ B, v = fun i ↦ obj U (x i) := by
  choose x h using fun i ↦ obj_surjective (v i)
  exact ⟨x, funext fun i ↦ (h i).symm⟩

variable (κ) in
/-- The model of every ultrafilter U satisfies ZFC. -/
theorem model_zfc (U : Ultra B) : ZFC (Mem : Model κ U → Model κ U → Prop) := by
  have om : ω < κ.ord := by
    rw [← ord_aleph0]
    exact ord_lt_ord.mpr k.large
  -- Every formula has a Boolean value, for all names of the variables.
  have formula {n : ℕ} (φ : Formula (n + 1)) (p : Fin n → Names κ B) (y : Names κ B) :
      HasValue fun U ↦ φ.Holds Mem (Fin.snoc (α := fun _ ↦ Model κ U) (fun i ↦ obj U (p i))
        (obj U y)) := by
    convert HasValue.formula φ (Fin.snoc (α := fun _ ↦ Names κ B) p y) using 3 with U
    exact (Fin.comp_snoc _ _ _).symm
  exact {
    extensionality _ _ := ext
    foundation _ h := exists_minimal h.choose_spec
    pairing x y := by
      obtain ⟨x, rfl⟩ := obj_surjective x
      obtain ⟨y, rfl⟩ := obj_surjective y
      exact ⟨_, mem_unordered x y⟩
    union x := by
      obtain ⟨A, h⟩ := exists_union x
      obtain ⟨x, rfl⟩ := obj_surjective x
      exact exists_set (S := fun U u ↦ ∃ y, Mem y (obj U x) ∧ Mem u y)
        ⟨A, fun u ⟨y, m, l⟩ ↦ h y u l m⟩
    powerset x := by
      obtain ⟨A, h⟩ := exists_power x
      obtain ⟨x, rfl⟩ := obj_surjective x
      exact exists_set (S := fun U u ↦ ∀ w, Mem w u → Mem w (obj U x)) ⟨A, h⟩
    infinity := by
      refine ⟨ordIn κ U ω, ⟨_, ordIn_mem om Ordinal.omega0_pos, fun y m ↦ ?_⟩, fun y m ↦ ?_⟩
      · apply forall_lt (S := fun _ _ ↦ False) (ord_pos.mpr (height_pos (B := B))) ?_ m
        exact fun p h ↦ (not_lt_bot h).elim
      apply forall_lt om ?_ m
      intro p h V
      have l := Ordinal.isSuccLimit_omega0.succ_lt h
      exact ⟨_, ordIn_mem om l, mem_ordIn_succ (l.trans om)⟩
    separation n φ p x := by
      obtain ⟨p, rfl⟩ := exists_names p
      obtain ⟨x, rfl⟩ := obj_surjective x
      obtain ⟨y, h⟩ := exists_sep (S := fun U u ↦ φ.Holds Mem (Fin.snoc (α := fun _ ↦ Model κ U)
        (fun i ↦ obj U (p i)) u)) x (formula φ p)
      exact ⟨_, h U⟩
    replacement n φ p x h := by
      obtain ⟨p, rfl⟩ := exists_names p
      let R (U : Ultra B) (u v : Model κ U) : Prop := φ.Holds Mem (Fin.snoc
        (α := fun _ ↦ Model κ U) (Fin.snoc (α := fun _ ↦ Model κ U) (fun i ↦ obj U (p i)) u) v)
      have hR (u v : Names κ B) : HasValue fun U ↦ R U (obj U u) (obj U v) := by
        convert formula φ (Fin.snoc (α := fun _ ↦ Names κ B) p u) v using 4 with U
        exact (Fin.comp_snoc _ _ _).symm
      obtain ⟨A, hA⟩ := exists_images hR x h
      obtain ⟨x, rfl⟩ := obj_surjective x
      refine exists_set (S := fun U v ↦ ∃ u, Mem u (obj U x) ∧ R U u v) ⟨A, fun v ⟨u, m, r⟩ ↦ ?_⟩
      obtain ⟨w, l, s⟩ := hA u m
      exact (h u m).unique r s ▸ l
    choice x := exists_selector x }

end

end BV
end TreeProperty
