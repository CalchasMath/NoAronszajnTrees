module

public import NoAronszajn.BooleanExtensions.GoodLimits

/-!
# Good sequences of cardinals

In the terminal forcing we build inverse systems of complete Boolean algebras over a fixed algebra
B, and we want the inverse limit to be good up to some cardinal ξ. What does B have to provide for
this? The answer is given by the theorem on inverse limits in BooleanExtensions/GoodLimits. The
sizes of the algebras increase along a sequence of cardinals. Let ν be the supremum of these sizes
at some limit of the system. Then two things are needed in V^B. Trees of height ν⁺ have to get
branches in the inverse limit, and for every regular d with ν⁺ < d ≤ ξ all extensions which are
centered over B by at most ν filters have to be good at d. In this chapter we isolate a property of
B which guarantees this for all limits at once.

**The idea.** The reader should think of an increasing sequence of cardinals which B preserves. All
cardinals between two neighbours of the sequence are collapsed, and two neighbours form a good pair:
the larger one becomes the successor of the smaller one, and it has the tree property for systems.
At a limit of the sequence we cannot ask for this. The supremum ν of the earlier cardinals is
singular, and between ν and the next member of the sequence there is the cardinal ν⁺. So we ask that
ν is a good singular cardinal, which takes care of ν⁺, and that ν⁺ forms a good pair with the next
member. This is a good sequence. The exact list of requirements is `IsGoodSequence`. It also
contains the corresponding requirements for the supremum μ of the whole sequence and for the
cardinals between μ⁺ and a given cardinal ξ, and the statement that 2^μ ≤ ξ holds in V^B.

Why is this enough? Let d be a regular cardinal with ν⁺ < d ≤ ξ. Either d is the successor of a good
singular cardinal, or it lies between the two members of a good pair and is collapsed, or it is the
larger member of such a pair. This case distinction is `IsGoodSequence.higher_at`, and
`IsGoodSequence.crosses` is the statement about the limits.

So it suffices to verify good pairs, good singular cardinals and a bound for powers, one at a time.
This is what the last parts of the proof do for the algebras of the global iteration.

## Main definitions

* `IsGoodSequence`: the requirements on a good sequence.

## Main results

* `IsGoodSequence.higher_at`: with a good sequence, every regular d with ν⁺ < d ≤ ξ is taken care
  of.
* `IsGoodSequence.crosses`, `IsGoodSequence.final_crosses`: a good sequence satisfies the hypotheses
  of the theorem on inverse limits at each of its limits and for the whole sequence.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u v
noncomputable section

namespace TreeProperty

/-! ### Cardinals between the members of a good pair

Suppose that (a, ξ) is a good pair and a < d ≤ ξ. If d < ξ, then d is collapsed to a, and if d = ξ,
then d has the tree property for systems. In both cases B provides what is needed for d in
extensions which are centered by ν filters, for any ν < a.
-/

section
open StageSystem InverseLimits Centering

/-- Let (a, ξ) be a good pair in V^B, and let ν < a. Then every d with a < d ≤ ξ satisfies the
condition `StageSystem.RequirementAbove`, from which we shall conclude that extensions which
are centered by ν filters are good at d. -/
theorem gap_height {B : Type u} [CompleteBooleanAlgebra B] {κ ν a ξ d : Cardinal.{u}} (s : ν < a)
    (h : IsGoodPair B a ξ) (l : a < d) (u : d ≤ ξ) : RequirementAbove B κ ν d := by
  rcases u.eq_or_lt with rfl | t
  · exact .inr ⟨a, s, .inl h⟩
  exact .inl ⟨a, l, h.collapse _ ((mk_ord_toType _).trans_lt t)⟩

/-! ### Good sequences

We come to the main definition of the chapter, and to the proof that a good sequence satisfies the
hypotheses of the theorem on inverse limits.
-/

/-- A good sequence in V^B. Its members are the sizes of the sets H(j), for j in the linear ordering
J. The cardinal μ is their supremum, and ξ is the cardinal up to which the requirements reach. -/
structure IsGoodSequence (B : Type u) [CompleteBooleanAlgebra B] {J : Type u} [LinearOrder J]
    (H : J → Type u) (μ ξ : Cardinal.{u}) : Prop where
  strict : ∀ i j, i < j → #(H i) < #(H j)
  /-- Every member is larger than the number of members. -/
  few : ∀ i, #J < #(H i)
  below : ∀ i, #(H i) < μ
  many : ∀ a < μ, ∃ i, a < #(H i)
  row : ∀ i j, i ⋖ j → IsGoodPair B #(H i) #(H j)
  reset : ∀ j, IsSuccLimit j → IsGoodPair B (succ (⨆ i : Set.Iio j, #(H i.val))) #(H j)
  cut : ∀ j, IsSuccLimit j → IsGoodSingular B (⨆ i : Set.Iio j, #(H i.val))
  final : IsGoodSingular B μ
  /-- Every cardinal d with μ⁺ < d ≤ ξ lies in the interval (a,b] which belongs to a good pair
  (a,b), where a ≥ μ⁺. -/
  top : ∀ d, succ μ < d → d ≤ ξ → ∃ a b, succ μ ≤ a ∧ a < d ∧ d ≤ b ∧ IsGoodPair B a b
  powers : ∀ I : Type u, #I ≤ μ → FewSubsetNames B I ξ

namespace IsGoodSequence
variable {B : Type u} [CompleteBooleanAlgebra B] {J : Type u} [LinearOrder J] {H : J → Type u}
    {κ μ ξ ν d : Cardinal.{u}} (h : IsGoodSequence B H μ ξ) (short : #J < κ)
include h

/-- Let ν < μ⁺. Every cardinal d with μ⁺ < d ≤ ξ satisfies the condition
`StageSystem.RequirementAbove`. -/
theorem above_top (m : ν < succ μ) (l : succ μ < d) (u : d ≤ ξ) : RequirementAbove B κ ν d := by
  obtain ⟨a, b, g, ad, db, pair⟩ := h.top d l u
  exact gap_height (m.trans_le g) pair ad db

/-- The cardinal μ is the supremum of the members. -/
theorem eq_iSup : μ = ⨆ i, #(H i) := by
  refine le_antisymm (le_of_not_gt fun z ↦ ?_) (ciSup_le' fun i ↦ (h.below i).le)
  obtain ⟨i, l⟩ := h.many _ z
  exact (le_ciSup (f := fun k ↦ #(H k)) bddAbove_of_small i).not_gt l

/-- At a limit j the members before j are smaller than their supremum. -/
theorem lt_iSup {j : J} (lim : IsSuccLimit j) (i : Set.Iio j) :
    #(H i.val) < ⨆ i : Set.Iio j, #(H i.val) := by
  obtain ⟨m, a, b⟩ := lim.isSuccPrelimit.lt_iff_nonempty_Ioo.mp i.property
  exact (h.strict _ _ a).trans_le (le_ciSup (f := fun i : Set.Iio j ↦ #(H i.val))
    Cardinal.bddAbove_of_small ⟨m, b⟩)

include short

/-- Let a good sequence for the cardinals μ and ξ be given, with a well-ordered index set which has
fewer than κ elements. Let ν < μ, and let d be a regular cardinal with ν⁺ < d ≤ ξ. Then B satisfies
the condition `StageSystem.RequirementAbove` at d, from which we shall conclude that extensions
which are centered by ν filters are good at d. The hypotheses `start`, `tail` and `next` say that
the first member is smaller than d, and that ν lies below all members of the sequence which matter
for d. -/
theorem higher_at [WellFoundedLT J] (start : ∀ k, IsMin k → #(H k) < d)
    (tail : ∀ j, IsSuccLimit j → d ≤ #(H j) → ν ≤ ⨆ i : Set.Iio j, #(H i.val))
    (next : ∀ i k, i ⋖ k → d ≤ #(H k) → ν < #(H i)) (reg : d.IsRegular) (l : succ ν < d) (u : d ≤ ξ)
    (m : ν < μ) : RequirementAbove B κ ν d := by
  -- If d > μ⁺, then d belongs to the interval of a good pair.
  rcases lt_or_ge (succ μ) d with g | g
  · exact h.above_top (m.trans (lt_succ _)) g u
  -- If d = μ⁺, then we use that μ is a good singular cardinal.
  rcases le_or_gt d μ with v | v
  swap
  · refine .inr ⟨μ, m, .inr ⟨le_antisymm g (succ_le_of_lt v), ?_, h.final⟩⟩
    have e := h.eq_iSup
    exact (e ▸ cof_iSup_le fun i ↦ (h.below i).trans_eq e).trans_lt short
  -- We are left with the case d < μ; note that d ≠ μ, as μ is singular. Let k be the least index
  -- with d ≤ |H(k)|.
  have v := v.lt_of_ne fun f ↦
    h.final.sing.not_ge (show μ.IsRegular by rwa [← f]).le_cof_ord
  obtain ⟨i₀, r⟩ := h.many _ v
  obtain ⟨k, g, t⟩ := (wellFounded_lt (α := J)).has_min {k | d ≤ #(H k)} ⟨i₀, r.le⟩
  have early : ∀ i < k, #(H i) < d := fun i e ↦ lt_of_not_ge fun w ↦ t i w e
  have n : ¬IsMin k := fun m ↦ (start k m).not_ge g
  -- If k has an immediate predecessor i, then d belongs to the interval of the good pair given by
  -- i and k.
  by_cases s : ∃ i, i ⋖ k
  · obtain ⟨i, s⟩ := s
    exact gap_height (next i k s g) (h.row i k s) (early i s.lt) g
  -- Otherwise k is a limit. Let a be the supremum of the earlier members. Then a < d, because d
  -- is regular and there are few indices.
  have lim : IsSuccLimit k := ⟨n, fun i e ↦ s ⟨i, e⟩⟩
  have va := tail k lim g
  have ad : (⨆ i : Set.Iio k, #(H i.val)) < d := by
    obtain ⟨i, e⟩ := not_isMin_iff.mp n
    exact Cardinal.iSup_lt_of_lt_cof_ord (((mk_set_le _).trans_lt ((h.few i).trans
      (early _ e))).trans_eq reg.cof_ord.symm) fun i ↦ early _ i.property
  -- If d > a⁺, we use the good pair which consists of a⁺ and the member at k. If d = a⁺, we use
  -- that a is a good singular cardinal.
  rcases (succ_le_of_lt ad).lt_or_eq with q | rfl
  · exact gap_height (va.trans_lt (lt_succ _)) (h.reset k lim) q g
  exact .inr ⟨_, va.lt_of_ne fun f ↦ l.ne (by rw [f]), .inr ⟨rfl,
    ((cof_iSup_le (h.lt_iSup lim)).trans (mk_set_le _)).trans_lt short, h.cut k lim⟩⟩

/-- Let a good sequence be given, with a well-ordered index set which has fewer than κ elements.
Then at each limit j of the sequence the algebra B satisfies the hypotheses of the theorem on
inverse limits, for the supremum of the members before j. -/
theorem crosses [WellFoundedLT J] {j : J} (lim : IsSuccLimit j) :
    ReadyForLimit B (fun i : Set.Iio j ↦ H i.val) κ ξ := by
  have at' (i : J) (e : i < j) : #(H i) ≤ ⨆ i : Set.Iio j, #(H i.val) :=
    le_ciSup (f := fun i : Set.Iio j ↦ #(H i.val)) Cardinal.bddAbove_of_small ⟨i, e⟩
  have big : (⨆ i : Set.Iio j, #(H i.val)) < #(H j) := (lt_succ _).trans (h.reset j lim).lt
  -- Let ν be the supremum of the members before j. It is a good singular cardinal.
  refine ⟨h.lt_iSup lim, h.cut j lim, fun d l u reg ↦ ?_⟩
  -- Let d > ν⁺ be regular. An index k with d ≤ |H(k)| is not smaller than j. So the hypotheses of
  -- the last theorem about smaller indices are satisfied.
  have late {k : J} (g : d ≤ #(H k)) : j ≤ k := le_of_not_gt fun e ↦
    ((lt_succ _).trans l).not_ge (g.trans (at' k e))
  refine h.higher_at short (fun i m ↦ lt_of_not_ge fun g ↦ lim.not_isMin (m.mono (late g))) ?_ ?_
    reg l u (big.trans (h.below j))
  · intro k _ g
    exact ciSup_le' fun i ↦ le_ciSup (f := fun i : Set.Iio k ↦ #(H i.val))
      Cardinal.bddAbove_of_small ⟨i.val, i.property.trans_le (late g)⟩
  · intro i k s g
    have e : j ≤ i := by
      rcases (late g).eq_or_lt with rfl | m
      · exact (lim.isSuccPrelimit i s).elim
      exact s.le_of_lt m
    exact big.trans_le (e.eq_or_lt.elim (fun f ↦ by rw [f]) fun f ↦ (h.strict _ _ f).le)

omit short in
/-- For the whole sequence, too, B satisfies the hypotheses of the theorem on inverse limits. -/
theorem final_crosses : ReadyForLimit B H κ ξ := by
  simp only [ReadyForLimit, ← h.eq_iSup]
  exact ⟨h.below, h.final, fun _ l u _ ↦ h.above_top (lt_succ μ) l u⟩

end IsGoodSequence

end

/-! ### The supremum of an ω-sequence -/

section
variable {h : ℕ → Cardinal.{u}} (up : StrictMono h)
include up

/-- The members of a strictly increasing ω-sequence are smaller than its supremum. -/
theorem lt_iSup_nat (n : ℕ) : h n < ⨆ n, h n :=
  (up n.lt_succ_self).trans_le (le_ciSup bddAbove_of_small (n+1))

/-- The supremum of a strictly increasing ω-sequence of cardinals has cofinality ω. -/
theorem cof_iSup_nat : (⨆ n, h n).ord.cof = ℵ₀ := by
  rw [Ordinal.iSup_ord]
  simpa using Ordinal.lift_cof_iSup (f := fun n ↦ (h n).ord) fun _ _ l ↦ ord_lt_ord.mpr (up l)

end

end TreeProperty
