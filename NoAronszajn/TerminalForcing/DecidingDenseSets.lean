module

public import NoAronszajn.BooleanModels.ThreeProperties
public import NoAronszajn.TerminalForcing.Candidates

/-!
# Deciding fewer than κ dense sets inside one condition

Why should κ stay regular when we force with small algebras? Suppose that fewer than κ questions are
asked about the generic object. We could answer them one after the other, extending the given
condition a little each time. But then we would have a long descending sequence of conditions, and
there is no reason why such a sequence should have a lower bound. What we want to show is that one
condition can answer all the questions at once, inside its own algebra.

We say that a condition q decides a dense set Δ if for densely many elements y of its algebra E the
algebra E↾y extends a member of Δ. Thus the generic filter for E, an algebra with fewer than κ
elements, already shows where the generic filter for the whole forcing meets Δ. We call the forcing
rich if below every condition there is a condition, of a length as large as we please, which decides
fewer than κ given dense sets. The first part of the chapter shows that this is all we need.
Consider a sequence of fewer than κ truth values in the extension by the terminal forcing. To
determine these values is a matter of fewer than κ dense sets, so below some q the sequence belongs
to the extension by the algebra of q. It follows that κ stays regular, and that a set of size less
than κ has fewer than κ subsets. It also follows that the extension is good at every regular d < κ.
For we may take a condition q whose length is at least d; its algebra is good at d, and the rest of
the forcing adds no new subsets of d.

**The idea.** We find q in the following way. Let p be a condition of length δ, and let a list of δ
dense sets be given, in which every set occurs again and again. We fix a second, much larger length
and work over its base B. We build a run, that is, an inverse system of algebras X_a over B, for a <
δ, with homomorphisms from the later algebras back to the earlier ones. The first algebra extends p.
In the step from X_a to the next algebra we see to it that this next algebra extends members of the
a-th dense set, below densely many of its elements. At limits we take the inverse limit. The limit
of the whole run is an algebra over B with fewer than κ elements, and it remembers all that we have
put in: it extends p below one of its elements, and it extends members of each of the dense sets
below densely many of them. We label the elements of this limit, pass to a relative algebra, and
have found q.

The reader who has seen Prikry forcing will recognize the pattern. There is a cardinal c, larger
than all data of p and smaller than the new length; every step of the run is a measure which is
complete for families of fewer than c sets; and in the extension by the limit c is singular with
cofinality δ. What is unusual is that a measure takes its values in the algebra which has been built
so far.

What can go wrong in a run? There has to be a first algebra, there have to be steps, and the inverse
limits have to be good up to the new length. The first and the last of these are statements about
the bases. They have been collected in `TerminalForcing.RunAt`, and their proof is left to the parts
which analyse the global iteration. The steps are the heart of the matter, and the remaining three
chapters of this part are devoted to them. The upshot of the present chapter is
`TerminalForcing.HasRuns.exists_model`: if κ and the bases satisfy some numerical assumptions, if
there is a non-trivial admissible algebra over one of the bases, and if there are runs for all lists
of dense sets, then there is a model of ZFC in which no regular cardinal above ω₁ carries an
Aronszajn tree.

## Main definitions

* `TerminalForcing.Condition.Decides`: a condition decides a set of conditions inside its algebra.
* `TerminalForcing.IsRich`: below every condition fewer than κ dense sets can be decided by one
  condition.
* `TerminalForcing.RunAt.HasSteps`: from every algebra which may occur in a run there is a step
  which takes care of a given dense set.
* `TerminalForcing.HasRuns`: there are runs for all lists of dense sets.

## Main results

* `TerminalForcing.IsRich.preservesRegular`, `TerminalForcing.IsRich.threeProperties`: the
  completion of a rich forcing preserves the regularity of κ, and it has the three properties from
  which the model is obtained.
* `TerminalForcing.exists_condition_deciding`: a small algebra which extends p, and which extends
  members of the dense sets below densely many elements, gives a condition q ≤ p which decides these
  dense sets.
* `TerminalForcing.RunAt.decide`: one run gives a condition which decides all dense sets of its
  list.
* `TerminalForcing.HasRuns.exists_model`: the reduction of the main theorem to the existence of
  runs.
-/

@[expose] public section

open Cardinal Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.TerminalForcing
open StageMaps InverseLimits StageSystem
open scoped BV.ConeAlgebra

variable {S : BaseSystem.{u}} {κ c δ : Cardinal.{u}} {i : S.I}

/-! ### What it means to decide a dense set

Let q be a condition with the algebra E. A generic filter for the terminal forcing which contains q
induces a generic filter for E, and in general we expect to need the larger filter in order to know
where a dense set Δ is met. The condition q decides Δ if the smaller one is enough. So there are
fewer than κ members of Δ which matter below q. It follows that κ stays regular if fewer than κ
dense sets can be decided by one condition. For let f be a name for a function to κ whose domain has
fewer than κ elements. Suppose that q decides, for every x, the set of the conditions which force a
bound for f(x). Then only fewer than κ bounds matter below q, and so q forces that f is bounded.
-/

namespace Condition
variable {q r : Condition κ S}

/-- Say that q decides the set Δ if and only if for densely many y in the algebra E of q the algebra
E↾y extends a member of Δ. Intuitively, then, the generic filter for the algebra of q knows where Δ
is met. -/
def Decides (q : Condition κ S) (Δ : Set (Condition κ S)) : Prop :=
  ∀ x : q.alg.C, x ≠ ⊥ → ∃ y ≤ x, y ≠ ⊥ ∧ ∃ d ∈ Δ, Nonempty (Extension d.alg (below q.alg y))

/-- Let E be the algebra of q. If E↾y extends d, then every extension of q which forces y extends d.
-/
theorem le_of_forces (h : r ≤ q) {y : q.alg.C} (e : hom h y = ⊤) {d : Condition κ S}
    (f : Extension d.alg (below q.alg y)) : r ≤ d :=
  ⟨(h.some.ofBelow e).comp f⟩

end Condition

open Condition

local notation "m" => (regularCompletionMap (P := Condition κ S))

/-- Say that the forcing is rich if and only if, for fewer than κ dense sets and for every d < κ,
there is below every condition p a condition q which decides all these sets and whose length is at
least d. -/
def IsRich (κ : Cardinal.{u}) (S : BaseSystem.{u}) : Prop :=
  ∀ (p : Condition κ S) (d : Cardinal.{u}), d < κ → ∀ (J : Type u), #J < κ →
    ∀ Δ : J → Set (Condition κ S), (∀ j p, ∃ q ≤ p, q ∈ Δ j) →
      ∃ q ≤ p, d ≤ q.length ∧ ∀ j, q.Decides (Δ j)

/-- If κ is regular and the forcing is rich, then its completion preserves the regularity of κ. -/
theorem IsRich.preservesRegular (reg : κ.IsRegular) (w : IsRich κ S) :
    PreservesRegular (RegularCompletion (Condition κ S)) κ := by
  intro X hX f one
  -- Let f be a name for a partial function from X to κ. The set Δ x consists of the conditions
  -- which force a bound c for the value of f at x.
  let Δ (x : X) : Set (Condition κ S) := {p | ∃ c, ∀ k, c ≤ k → m p ≤ (f x k)ᶜ}
  have dense x p : ∃ q ≤ p, q ∈ Δ x := by
    have _ := Cardinal.noMaxOrder reg.aleph0_le
    have _ : Nonempty (Idx κ) := nonempty_ord_toType reg.pos.ne'
    by_cases z : ∃ b, m p ⊓ f x b ≠ ⊥
    · obtain ⟨b, hb⟩ := z
      obtain ⟨q, hq, l⟩ := (m).exists_le_apply_le_of_inf_ne_bot hb
      obtain ⟨c, bc⟩ := exists_gt b
      exact ⟨q, hq, c, fun k ck ↦ l.trans (le_compl_iff_disjoint_right.mpr
        (disjoint_iff.mpr (one x b k (bc.trans_le ck).ne)))⟩
    push Not at z
    exact ⟨p, le_rfl, Classical.arbitrary _, fun k _ ↦
      le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (z k))⟩
  refine top_unique ((m).le_of_forall_le_imp_le fun _ _ ↦
    (m).le_of_forall_le_exists_le fun p _ ↦ ?_)
  -- Some q ≤ p decides all these sets. For every x and every nonzero y in the algebra of q we
  -- choose u ≤ y such that below u the algebra extends a member d of Δ x. There are fewer than κ
  -- pairs (x,y), and so there is a common bound c for the bounds which are forced by all these d.
  obtain ⟨q, hq, _, dec⟩ := w p #X hX X hX Δ dense
  choose u uy nu d hd e using fun z : X × Posets.NonzeroElement q.alg.C ↦ dec z.1 z.2.1 z.2.2
  choose b hb using hd
  obtain ⟨c, hc⟩ := exists_strict_bound reg
    (prod_small reg.aleph0_le hX ((mk_subtype_le _).trans_lt q.mk_algebra_lt)) b
  -- Suppose that an extension r of q forces a value k ≥ c at x. Let y be the least element which is
  -- forced by r. Then some extension t of r forces u. So t extends d, and this is impossible.
  refine ⟨q, hq, le_iSup_of_le c (le_iInf fun x ↦ le_iInf₂ fun k ck ↦ ?_)⟩
  rw [le_compl_iff_disjoint_right, disjoint_iff]
  by_contra z
  obtain ⟨r, hr, hk⟩ := (m).exists_le_apply_le_of_inf_ne_bot z
  let y := (x, q.forcedPart ⟨r, hr⟩)
  have n : hom hr (u y) ≠ ⊥ := by
    rw [← top_inf_eq (hom hr (u y))]
    exact inf_map_ne_bot _ (uy y) (nu y)
  obtain ⟨t, tr, h⟩ := exists_restriction r n
  exact (m).not_le_compl_of_le (((m).monotone tr).trans hk) (((m).monotone (le_of_forces
    (tr.trans hr) ((hom_comp hr tr _).trans h) (e y).some)).trans (hb y k ((hc y).le.trans ck)))

/-! ### Statements about the terminal forcing as elements of a small algebra

Let b be an element of the completion of the terminal forcing. The conditions which force b or force
its negation form a dense set. If q decides this set, then b is, below q, an element of the algebra
of q. We apply this to fewer than κ elements b at once. The result which matters is
`IsRich.addsNoSubsets`: if a is the length of p, then the terminal forcing below p adds no new
subsets of a to the extension by the algebra of p. For such a subset belongs to the extension by the
algebra of some q ≤ p, and by definition an extension of p adds no new subsets of a.
-/

/-- If q decides the set of all conditions which force b or its complement, then b agrees below q
with the value of an element of the algebra of q. -/
theorem Condition.Decides.exists_eq {q : Condition κ S} {b : RegularCompletion (Condition κ S)}
    (h : q.Decides {r | m r ≤ b ∨ m r ≤ bᶜ}) : ∃ y, m q ⊓ b = (toCompletion q y).val := by
  -- Let y be the join of all elements whose value lies below b, and let y' be the join of all
  -- elements whose value lies below the complement of b.
  let V (x : q.alg.C) := (toCompletion q x).val
  let y (b : RegularCompletion (Condition κ S)) := sSup {x | V x ≤ b}
  have below (b) : V (y b) ≤ b := by
    change (toCompletion q (sSup _)).val ≤ b
    rw [map_sSup, Set.Iic.coe_sSup]
    refine sSup_le ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hx
  -- Then y ⊔ y' = 1, because q decides the set.
  have top : y b ⊔ y bᶜ = ⊤ := by
    by_contra n
    obtain ⟨z, l, nz, d, hd, ⟨f⟩⟩ := h (y b ⊔ y bᶜ)ᶜ fun e ↦ n (compl_eq_bot.mp e)
    have low : V z ≤ m d := le_of_forall_extension (toCompletion q z).2 fun r hr l ↦
      (m).monotone (le_of_forces hr ((le_toCompletion_iff hr z).mp l) f)
    have k : z ≤ y b ⊔ y bᶜ := hd.elim (fun k ↦ (le_sSup (low.trans k)).trans le_sup_left)
      fun k ↦ (le_sSup (low.trans k)).trans le_sup_right
    exact nz (bot_unique ((le_inf k l).trans inf_compl_eq_bot.le))
  refine ⟨y b, ?_⟩
  have e : m q = V (y b) ⊔ V (y bᶜ) := by
    have e : toCompletion q (y b ⊔ y bᶜ) = toCompletion q (y b) ⊔ toCompletion q (y bᶜ) :=
      map_sup _ _ _
    rw [top, map_top] at e
    exact congrArg Subtype.val e
  refine (congrArg (· ⊓ b) e).trans ?_
  change (V (y b) ⊔ V (y bᶜ)) ⊓ b = V (y b)
  rw [inf_sup_right, inf_eq_left.mpr (below b),
    disjoint_iff.mp (le_compl_iff_disjoint_right.mp (below bᶜ)), sup_bot_eq]

/-- If the forcing is rich, then no new subsets of the length of p are added by the homomorphism
from the algebra of p to the completion. -/
theorem IsRich.addsNoSubsets (w : IsRich κ S) (p : Condition κ S) :
    AddsNoSubsets p.toCompletion (Idx p.length) := by
  intro f z nz
  -- Below z we find a condition p', and below p' a condition q such that the sequence f comes from
  -- a sequence g in the algebra of q.
  obtain ⟨p', l, hz⟩ := (m).exists_le_apply_le_of_le (fun e ↦ nz (Subtype.ext e)) z.2
  obtain ⟨q, ql, _, dec⟩ := w p' _ p.length_lt _ ((mk_ord_toType _).trans_lt p.length_lt)
    (fun i ↦ {r | m r ≤ (f i).val ∨ m r ≤ (f i).valᶜ}) fun i p ↦ decide_bit m p (f i).val
  choose g hg using fun i ↦ (dec i).exists_eq
  -- The extension from p to q adds no new sequences of this length. So below some x in the algebra
  -- of q the sequence g comes from a sequence g' in the algebra of p.
  have qp := ql.trans l
  obtain ⟨x, _, nx, g', hx⟩ := qp.some.reads g ⊤ top_ne_bot
  let V := q.toCompletion
  have low : (V x).val ≤ m q := (V x).2
  refine ⟨⟨(V x).val, low.trans ((m).monotone qp)⟩, low.trans (((m).monotone ql).trans hz),
    fun k ↦ ?_, g', fun i ↦ Subtype.ext ?_⟩
  · obtain ⟨t, tq, e⟩ := exists_restriction q nx
    exact (m).ne_bot t (bot_unique
      (((le_toCompletion_iff tq x).mpr e).trans_eq (congrArg Subtype.val k)))
  · change (V x).val ⊓ (f i).val = (V x).val ⊓ (p.toCompletion (g' i)).val
    have cut (b) : (V x).val ⊓ b = (V x).val ⊓ (m q ⊓ b) := by
      rw [← inf_assoc, inf_eq_left.mpr low]
    rw [cut, hg, cut (p.toCompletion _).val, toCompletion_hom qp]
    exact congrArg Subtype.val
      ((map_inf V _ _).symm.trans ((congrArg V (hx i)).trans (map_inf V _ _)))

/-- If κ is inaccessible and the forcing is rich, then its completion has the three properties from
which the model is obtained. -/
theorem IsRich.threeProperties (hκ : κ.IsInaccessible) (w : IsRich κ S) :
    ThreeProperties κ (RegularCompletion (Condition κ S)) := by
  -- A value is 1 if below every condition there is a condition q of large length which is below it.
  have dense {v : RegularCompletion (Condition κ S)} {d : Cardinal.{u}} (hd : d < κ)
      (h : ∀ q : Condition κ S, d ≤ q.length → m q ≤ v) : v = ⊤ :=
    top_unique ((m).le_of_forall_le_imp_le fun p _ ↦ (m).le_of_forall_le_exists_le fun p' _ ↦ by
      obtain ⟨q, qp, hq, _⟩ :=
        w p' d hd PEmpty (by simpa using hκ.pos) (fun x ↦ x.elim) fun x ↦ x.elim
      exact ⟨q, qp, h q hq⟩)
  refine ⟨fun X hX ↦ dense hX fun q hq ↦ ?_, fun d k r ↦ dense k fun q hq ↦ ?_,
    w.preservesRegular hκ.isRegular⟩
  -- Few subsets. There are fewer than κ functions from X to the algebra of q, because κ is
  -- inaccessible, and every subset of X in the extension is given by one of them.
  · refine ((w.addsNoSubsets q).of_card_le hq).le_fewVal ?_
    rw [mk_arrow, lift_id, lift_id]
    exact strong_power_small hκ.aleph0_lt.le hκ.isStrongLimit q.mk_algebra_lt hX
  -- Good at d. The algebra of q is good at d. The completion below q has no new subsets of d, so it
  -- is good at d as well.
  exact le_goodVal
    (q.spec.1.isAdmissible.isGoodUpTo.map (.of_addsNoSubsets (w.addsNoSubsets q)) d hq r)

/-! ### From an algebra to a condition

Suppose that we have found, by whatever means, a small admissible algebra X over the base at i which
extends p below some element, and which extends members of all the sets Δ j below densely many
elements. Then some X↾y₀ extends p, and this algebra is a condition which decides all the sets.
-/

/-- Let X be an admissible algebra over the base at i with fewer than κ elements and labels, and let
the length of i be less than κ. Suppose that X↾y₀ extends p, where y₀ is not 0,
and that for densely many y in X the algebra X↾y extends a member of Δ j, for every j. Then some
condition q ≤ p with the length of i decides all sets Δ j. -/
theorem exists_condition_deciding {N : Set κ.ord.ToType} {X : LabelledStage N (S.B i)}
    (low : S.length i < κ) (names : #N < κ) (small : #X.C < κ)
    (ok : IsAdmissible (S.length i) X.K) {p : Condition κ S} {y₀ : X.C} (n : y₀ ≠ ⊥)
    (f₀ : Extension p.alg (below X y₀)) {J : Type u} {Δ : J → Set (Condition κ S)}
    (all : ∀ j x, x ≠ ⊥ → ∃ y ≤ x, y ≠ ⊥ ∧ ∃ d ∈ Δ j, Nonempty (Extension d.alg (below X y))) :
    ∃ q ≤ p, q.length = S.length i ∧ ∀ j, q.Decides (Δ j) := by
  have mk : #(Set.univ : Set κ.ord.ToType) = κ := mk_univ.trans (mk_ord_toType κ)
  obtain ⟨q, -, -, len, f, bij⟩ := exists_condition_extending (Set.subset_univ N)
    ((ok.aleph0_lt.trans low).le.trans_eq mk.symm) (names.trans_eq mk.symm)
    (small.trans_eq mk.symm) mk.le low ok n
  refine ⟨q, ⟨f.comp f₀⟩, len, fun j x nx ↦ ?_⟩
  -- The algebra of q is isomorphic to X↾y₀. So let z ≤ y₀ correspond to x.
  obtain ⟨z, rfl⟩ := bij.2 x
  obtain ⟨y, yz, ny, d, hd, ⟨e⟩⟩ := all j z.val fun k ↦
    nx ((congrArg f.hom (Subtype.ext k : z = ⊥)).trans (map_bot f.hom))
  let y' : (below X y₀).C := ⟨y, yz.trans z.2⟩
  let g := (Extension.toBelow (f.hom y')).comp (f.comp (.toBelow y₀))
  refine ⟨f.hom y', OrderHomClass.mono f.hom yz, fun k ↦
    ny (congrArg Subtype.val (bij.1 (k.trans (map_bot f.hom).symm))), d, hd,
      ⟨(g.ofBelow (x := y) ?_).comp e⟩⟩
  have r : BV.ConeAlgebra.restrict y₀ y = y' := BV.ConeAlgebra.section_eq y'
  exact (congrArg (fun v ↦ BV.ConeAlgebra.restrict (f.hom y') (f.hom v)) r).trans
    (BV.ConeAlgebra.full_iff.mpr le_rfl)

/-! ### What happens in the limit

In the inverse system of a run the homomorphisms go from the later algebras back to the earlier
ones, and the elements of the inverse limit are threads. Suppose that some algebra of the system
extends p below u, and that a thread x meets u at this place. We claim that the limit extends p
below some thread y ≤ x. Intuitively, then, nothing which has been achieved at some step is lost
later. The reason is this. For a continuous system the projection from the limit to each of the
algebras is onto, and it preserves joins of fewer than c elements. So a homomorphism which is
defined on the algebra of p, and this algebra is smaller than c, can be lifted along the projection.
The work has been done in BooleanExtensions/ConstructionOfSystems, where the general form of the
argument is `StageMaps.exists_lifting_below`.
-/

section
variable {N : Set κ.ord.ToType} {J : Type u} [LinearOrder J] {A : J → LabelledStage N (S.B i)}
    {R : InverseSystem c (fun j ↦ (A j).C)} {p : Condition κ S}

/-- Let c be an uncountable strong limit cardinal, let the system be continuous, with homomorphisms
which are the identity on the base and respect the labels, and let p be small for c. If the k-th
algebra extends p below u, and if the k-th coordinate of the thread x meets u, then the limit
extends p below some nonzero thread y ≤ x. -/
theorem exists_extension_limit (n : ℵ₀ < c) (st : c.IsStrongLimit)
    (a : RespectsLabels A R) (cont : InverseLimits.Continuous R) (s : p.IsSmall c) {k : J}
    {u : (A k).C}
    (f : Extension p.alg (below (A k) u)) {x : InverseLimit R} (pos : x.val k ⊓ u ≠ ⊥) :
    ∃ y ≤ x, y ≠ ⊥ ∧ Nonempty (Extension p.alg (below (limitStage A R a) y)) := by
  choose mem tag using f.map_tag
  -- The labels of p and the elements of its base must keep their values. There are fewer than c of
  -- them; the threads which belong to them are denoted by v.
  let L := limitStage A R a
  let v : p.dom ⊕ S.B p.i → InverseLimit R :=
    Sum.elim (fun t ↦ L.tag ⟨t, mem t⟩) fun b ↦ L.K (S.toLonger f.length_le b)
  have few : #(p.dom ⊕ S.B p.i) < c := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt n.le s.mk_dom_lt s.mk_base_lt
  obtain ⟨y, yx, ny, M, h, e⟩ := exists_lifting_below n st s.length_lt
    (p.mk_algebra_le.trans_lt s.mk_dom_lt) few (evalAt_surjective R cont k)
    (evalAt_preservesSmallJoins R k) f.reads (Sum.elim p.alg.tag p.alg.K) v
    (Sum.rec tag f.map_base) pos
  exact ⟨y, yx, ny, ⟨f.length_le, M, h, fun t ↦ ⟨mem t, e (.inl t)⟩, fun b ↦ e (.inr b)⟩⟩

/-- Let c be an uncountable strong limit cardinal, and let a continuous inverse system be given,
whose homomorphisms are the identity on the base and respect the labels. If algebras which take care
of D occur cofinally often, then for every nonzero thread x there is a nonzero thread y ≤ x such
that the limit extends a member of D below y. -/
theorem exists_extension_member (n : ℵ₀ < c) (st : c.IsStrongLimit) (a : RespectsLabels A R)
    (cont : InverseLimits.Continuous R) {D : Set (Condition κ S)}
    (often : ∀ s, ∃ j ≥ s, TakesCareOf c D (A j)) {x : InverseLimit R} (nx : x ≠ ⊥) :
    ∃ y ≤ x, y ≠ ⊥ ∧ ∃ d ∈ D, Nonempty (Extension d.alg (below (limitStage A R a) y)) := by
  -- The thread x is not 0 at some s, hence at all later places. We go to a place j beyond s where
  -- the algebra takes care of D. There x meets some u below which this algebra extends a member of
  -- D.
  obtain ⟨s, v⟩ := InverseLimits.exists_coordinate_ne_bot R nx
  obtain ⟨j, js, h⟩ := often s
  obtain ⟨⟨u, d, hd, z, ⟨f⟩⟩, l⟩ : ∃ u : {u : (A j).C // ∃ d ∈ D, d.IsSmall c ∧
      Nonempty (Extension d.alg (below (A j) u))}, x.val j ⊓ u.val ≠ ⊥ := by
    by_contra! no
    apply InverseLimits.later R v js
    rw [← inf_top_eq (x.val j), ← show _ = ⊤ from h, inf_iSup_eq, iSup_eq_bot.mpr no]
  obtain ⟨y, yx, ny, g⟩ := exists_extension_limit n st a cont z f l
  exact ⟨y, yx, ny, d, hd, g⟩

end

/-! ### A run

We put the pieces together. Let a place for a run of length δ at c be given, and suppose that from
every algebra which might occur at the step a there is a step to one which takes care of the a-th
dense set. This is what the later chapters have to prove. Nothing is said on how the algebra was
obtained. The recursion theorem of BooleanExtensions/ConstructionOfSystems constructs the run, and
its limit decides all the dense sets.
-/

/-- Say that there are steps for D at the place a if and only if the following holds. Let X be an
algebra over the base at i, with labels below c, which might occur in the run at the place a. Then
there are an algebra Y which might occur as well and which takes care of D, and a homomorphism F
from Y back to X with all the properties of a step. -/
def RunAt.HasSteps (w : RunAt S c δ) (a : δ.ord.ToType) (D : Set (Condition κ S)) : Prop :=
  ∀ X : LabelledStage (labelsBelow κ c) (S.B w.i), IsStageFor (w.V a) δ (S.length w.i) X.toStage →
    ∃ (Y : LabelledStage (labelsBelow κ c) (S.B w.i)) (F : BoundedLatticeHom Y.C X.C),
      IsStageFor (w.V a) δ (S.length w.i) Y.toStage ∧
      IsLegalStep c (w.V a) X.toStage Y.toStage F ∧ TakesCareOf c D Y ∧
      Function.Surjective F ∧ PreservesSmallJoins c F ∧ (∀ b, F (Y.K b) = X.K b) ∧
      ∀ s, F (Y.tag s) = X.tag s

/-- Let κ and the system satisfy the numerical assumptions. Let a place for a run at c be given
whose length δ is the length of p, and let p be small for c. If there are steps which take care of
the dense sets of a list, one after the other, and if every set of the list occurs cofinally often,
then some condition q ≤ p decides all of them. -/
theorem RunAt.decide (g : NumericalAssumptions S κ) (w : RunAt S c δ) {p : Condition κ S}
    (hp : p.IsSmall c) (e : p.length = δ) {J : Type u} {Δ : J → Set (Condition κ S)}
    {task : δ.ord.ToType → J} (often : ∀ j a, ∃ b ≥ a, task b = j)
    (steps : ∀ a, w.HasSteps a (Δ (task a))) :
    ∃ q ≤ p, q.length = S.length w.i ∧ ∀ j, q.Decides (Δ j) := by
  have hδ : ℵ₀ < δ := e ▸ p.aleph0_lt_length
  have _ : NoMaxOrder δ.ord.ToType := Cardinal.noMaxOrder hδ.le
  have _ : Nonempty δ.ord.ToType := nonempty_ord_toType (aleph0_pos.trans hδ).ne'
  have n : ℵ₀ < c := hδ.trans w.start_lt
  have short : #δ.ord.ToType < c := (mk_ord_toType δ).trans_lt w.start_lt
  -- These are the rules of the run. The algebra at a is as required, the first algebra extends p,
  -- and the algebra after it takes care of the set which is assigned to a.
  let P : StageRule δ.ord.ToType (labelsBelow κ c) (S.B w.i) := {
    AllowsStage := fun a X ↦ IsStageFor (w.V a) δ (S.length w.i) X.toStage ∧
      (IsMin a → Nonempty (Extension p.alg X))
    AllowsStep := fun a X Y F ↦ IsLegalStep c (w.V a) X.toStage Y.toStage F ∧
      TakesCareOf c (Δ (task a)) Y }
  have rules : CanBeFollowed c P := by
    refine ⟨fun a _ ↦ ?_, fun a b h X hX ↦ ?_, fun a l _ A R v ↦ ⟨?_, fun k ↦ (l.1 k).elim⟩⟩
    · obtain ⟨X, h, f⟩ := w.exists_first_algebra a hp e
      exact ⟨X, h, fun _ ↦ f⟩
    -- The number of the filters for the next algebra is at most the one which is allowed for the
    -- old algebra, and hence at most the one which is allowed for the new algebra.
    · obtain ⟨Y, F, s, t, r, on, sm, base, tag⟩ := steps a X hX.1
      obtain ⟨T, E, k, z⟩ := s.few
      exact ⟨Y, F, ⟨⟨⟨T, E, k.trans (w.grows h.le), z⟩, s.good, s.regular, s.nontrivial⟩,
        fun k ↦ (k.not_lt h.lt).elim⟩, ⟨t, r⟩, on, sm, base, tag⟩
    -- At a limit we take the inverse limit.
    · have _ : NoMaxOrder (Set.Iio a) := l.isSuccPrelimit.noMaxOrder_Iio
      exact StageSystem.limit_isStageFor (H := fun k : Set.Iio a ↦ w.V k) n w.start_lt
        (fun _ _ h ↦ w.grows h) v.continuous v.commute.1 (fun _ _ h ↦ (v.step h).1)
        (fun k ↦ (v.good k).1) (fun k ↦ w.lt_mk_V k) (w.limits a l) fun k ↦ w.grows (le_of_lt k.2)
  -- We follow the rules and obtain an inverse system A with homomorphisms R. Its limit is again as
  -- required, and so it is admissible.
  obtain ⟨A, R, v⟩ := exists_system short P rules
  have lim := StageSystem.limit_isStageFor n w.start_lt w.grows v.continuous
    v.commute.1 (fun _ _ h ↦ (v.step h).1) (fun a ↦ (v.good a).1) w.lt_mk_V w.final w.mk_V_le
  have st := w.inaccessible.isStrongLimit
  -- The first algebra extends p, and hence so does the limit, below some y₀.
  obtain ⟨a₀, min⟩ : ∃ a : δ.ord.ToType, IsMin a :=
    ⟨wellFounded_lt.min Set.univ ⟨Classical.arbitrary _, trivial⟩, fun _ _ ↦
      not_lt.mp (wellFounded_lt.not_lt_min Set.univ trivial)⟩
  obtain ⟨f⟩ := (v.good a₀).2 min
  have _ := (v.good a₀).1.nontrivial
  obtain ⟨y₀, -, n₀, ⟨f₀⟩⟩ := exists_extension_limit n st v.commute v.continuous hp
    ((Extension.toBelow (⊤ : (A a₀).C)).comp f) (x := ⊤) (by
      change ⊤ ⊓ ⊤ ≠ (⊥ : (A a₀).C)
      rw [inf_top_eq]
      exact top_ne_bot)
  obtain ⟨T, F, k, _⟩ := lim.few
  refine exists_condition_deciding (g.length_lt _)
    ((mk_labelsBelow (w.lt g).le).trans_lt (w.lt g))
    (F.card_lt g.inaccessible (g.mk_base_lt _) (k.trans_lt (w.mk_E_lt.trans (g.length_lt _))))
    (w.isAdmissible le_rfl lim) n₀ f₀ fun j x nx ↦
      exists_extension_member n st v.commute v.continuous (fun a ↦ ?_) nx
  obtain ⟨b, hb, rfl⟩ := often j a
  obtain ⟨b', h⟩ := v.continuous.exists_covBy b
  exact ⟨b', hb.trans h.le, (v.step h).2⟩

/-! ### Runs for all lists, and the model

This is the place where we stop for the moment. All that is missing are the runs: for every list of
δ dense sets we need a cardinal c and a place for a run of length δ at c such that there are steps
which take care of the dense sets of the list. The order of the choices matters. First the dense
sets are given; then we may choose c and the place, as large as we like.

A run is as long as the condition p, and therefore it treats only a list of dense sets which is
shorter than the length of p. This is no restriction. If the list is longer, we first use a run for
a trivial dense set, whose only effect is to raise the length of the condition above the length of
the list, and then a second one for the given dense sets. Moreover, every set of the list has to
occur cofinally often. For a thread may be 0 at all places up to a given one, and then it does not
notice what has been done there.
-/

/-- Say that there are runs for all lists if and only if the following holds. Let δ < κ be regular
and uncountable, let a list of δ dense sets be given, and let b < κ. Then there are a cardinal c > b
and a place for a run of length δ at c, such that for every a < δ there are steps at a which take
care of the a-th dense set. -/
def HasRuns (κ : Cardinal.{u}) (S : BaseSystem.{u}) : Prop :=
  ∀ δ : Cardinal.{u}, ℵ₀ < δ → δ.IsRegular → δ < κ →
    ∀ b < κ, ∀ Δ : δ.ord.ToType → Set (Condition κ S), (∀ a p, ∃ q ≤ p, q ∈ Δ a) →
      ∃ c > b, ∃ w : RunAt S c δ, ∀ a, w.HasSteps a (Δ a)

/-- Let δ be infinite and let T be a non-empty set of at most δ tasks. Then there is a list of tasks
of length δ in which every task occurs cofinally often. -/
theorem exists_cofinal_list (l : ℵ₀ ≤ δ) (T : Type u) [Nonempty T] (k : #T ≤ δ) :
    ∃ task : δ.ord.ToType → T, ∀ t j, ∃ i ≥ j, task i = t := by
  have size := mk_ord_toType δ
  -- Identify δ with δ × T, and let the i-th task be the second coordinate of i. If the task t did
  -- not occur after j, then the copy δ × {t} of δ would be contained in an initial segment of δ,
  -- which is too small.
  obtain ⟨e⟩ : Nonempty (δ.ord.ToType ≃ δ.ord.ToType × T) := by
    apply Cardinal.eq.mp
    rw [mk_prod, lift_id, lift_id, size]
    exact (mul_eq_left l k (mk_ne_zero _)).symm
  refine ⟨fun i ↦ (e i).2, fun t j ↦ ?_⟩
  by_contra! no
  let g : δ.ord.ToType → Set.Iio j := fun i ↦
    ⟨e.symm (i, t), not_le.mp fun h ↦ no (e.symm (i, t)) h (by rw [e.apply_symm_apply])⟩
  have a : Function.Injective g := fun _ _ h ↦
    congrArg Prod.fst (e.symm.injective (congrArg Subtype.val h))
  exact (mk_predecessors_lt δ j).not_ge (size.ge.trans (mk_le_of_injective a))

/-- If there are runs for all lists of dense sets, and if κ and the system satisfy the numerical
assumptions, then the forcing is rich. -/
theorem HasRuns.isRich (g : NumericalAssumptions S κ) (h : HasRuns κ S) : IsRich κ S := by
  -- First we consider a non-empty list which is shorter than the length of p. We arrange the given
  -- sets in a list as long as p, in which each of them occurs cofinally often, and choose c larger
  -- than all data of p.
  have short (p : Condition κ S) (d : Cardinal.{u}) (hd : d < κ) (J : Type u) [Nonempty J]
      (few : #J < p.length) (Δ : J → Set (Condition κ S)) (dense : ∀ j p, ∃ q ≤ p, q ∈ Δ j) :
      ∃ q ≤ p, d ≤ q.length ∧ ∀ j, q.Decides (Δ j) := by
    obtain ⟨task, often⟩ := exists_cofinal_list p.aleph0_lt_length.le J few.le
    obtain ⟨r, hr, small⟩ := p.exists_isSmall g.inaccessible g.mk_base_lt
    obtain ⟨c, hc, w, steps⟩ := h p.length p.aleph0_lt_length (g.regular _) p.length_lt (max d r)
      (max_lt hd hr) (Δ ∘ task) fun a ↦ dense (task a)
    obtain ⟨q, qp, e, dec⟩ :=
      w.decide g (small.mono ((le_max_right _ _).trans hc.le)) rfl often steps
    exact ⟨q, qp, ((le_max_left _ _).trans hc.le).trans (w.lt_length.le.trans_eq e.symm), dec⟩
  intro p d hd J hJ Δ dense
  -- In the general case we first decide the dense set of all conditions. This gives us nothing but
  -- a condition q ≤ p whose length is larger than d and larger than the given list.
  obtain ⟨q, qp, l, _⟩ := short p (succ (max #J d))
    (g.inaccessible.isStrongLimit.isSuccLimit.succ_lt (max_lt hJ hd)) PUnit
    (mk_punit.trans_lt (one_lt_aleph0.trans p.aleph0_lt_length)) (fun _ ↦ Set.univ)
    fun _ q ↦ ⟨q, le_rfl, trivial⟩
  have hi := (lt_succ _).trans_le l
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨q, qp, (le_max_right _ _).trans hi.le, fun j ↦ isEmptyElim j⟩
  obtain ⟨r, rq, v, u⟩ := short q d hd J ((le_max_left _ _).trans_lt hi) Δ dense
  exact ⟨r, rq.trans qp, v, u⟩

/-- Let κ and the system satisfy the numerical assumptions, let there be a non-trivial admissible
algebra over one of the bases, and let there be runs for all lists of dense sets. Then there is a
countable well-founded model of ZFC in which no regular cardinal above ω₁ carries an Aronszajn tree. -/
theorem HasRuns.exists_model (g : NumericalAssumptions S κ) (h : HasRuns κ S) {C : Type u}
    [CompleteBooleanAlgebra C] [Nontrivial C] {K : CompleteLatticeHom (S.B i) C}
    (k : IsAdmissible (S.length i) K) :
    ∃ (M : Type) (E : M → M → Prop), Countable M ∧ WellFounded E ∧
      NoAronszajn.ZFC E ∧ NoAronszajn.NoAronszajnTreesAboveOmega1 E := by
  -- The given algebra is a condition, and so the terminal forcing is not trivial.
  have mk : #(Set.univ : Set κ.ord.ToType) = κ := mk_univ.trans (mk_ord_toType κ)
  obtain ⟨T, F, few, _⟩ := k.centered
  have inf := g.inaccessible.aleph0_lt
  obtain ⟨p, -⟩ := exists_condition_extending (κ := κ)
    (X := (⟨⟨C, K⟩, fun _ ↦ ⊤⟩ : LabelledStage (∅ : Set κ.ord.ToType) (S.B i))) (x := (⊤ : C))
    (Set.empty_subset _) (inf.le.trans_eq mk.symm)
    ((mk_eq_zero (∅ : Set κ.ord.ToType)).trans_lt ((aleph0_pos.trans inf).trans_eq mk.symm))
    ((F.card_lt g.inaccessible (g.mk_base_lt i)
      (few.trans (g.length_lt i))).trans_eq mk.symm) mk.le (g.length_lt i) k top_ne_bot
  have _ : Nontrivial (RegularCompletion (Condition κ S)) := ⟨m p, ⊥, (m).ne_bot p⟩
  exact ((h.isRich g).threeProperties g.inaccessible).exists_model g.inaccessible.aleph0_lt

end TreeProperty.TerminalForcing
