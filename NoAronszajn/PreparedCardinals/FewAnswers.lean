module

public import NoAronszajn.Forcing.BranchLemmas

/-!
# Few possible answers

Let τ be a regular cardinal, and suppose that we ask fewer than τ questions about a generic object,
whose answers are elements of the ground model. If the forcing L has the τ-chain condition, then
there are fewer than τ possible answers altogether. This simple fact is used in every branch lemma.
There we have a system with fewer than τ relations and two conditions which can be made to disagree
about some of the relations. We want to bound the levels of these disagreements, for all relations
at the same time.

In the global iteration there is a case in which no such chain condition is available. Let τ = μ⁺,
where μ is singular, and suppose that Mitchell-type forcings have been performed for a sequence of
cardinals whose supremum is μ. They belong to L, and they are neither closed enough nor do they have
a small chain condition. In this chapter we show that L leaves few possible answers nevertheless.

**The idea.** We need the statement also beside a closed partial ordering Q. So the definition is as
follows (`LeavesFewAnswers`). Let Q be <τ-closed, and let fewer than τ questions about the product
of Q and L be given. Then below every condition there are a condition (q,l) and a set A of fewer
than τ answers, such that every question which is answered by an extension (q',l') of (q,l) is
answered by an element of A, at some (q,l'') with l'' ≤ l'. If L is itself the product of a
<τ-closed partial ordering and one with the τ-chain condition, then this is Easton's argument. We
construct a descending sequence in the closed factors, and at the same time, for every question, an
antichain of conditions of the other factor which have found an answer. When we cannot go on, all
these antichains are maximal.

In the critical case L factors at cofinally many cardinals b < μ: it is a projection of the product
of a <b-closed partial ordering and one with the b-chain condition, where both factors depend on b.
If there are fewer than μ questions, then we choose b above their number, and there are fewer than b
answers. If there are μ questions, then we divide them into cof μ many sets of size less than μ, and
we would like to treat these sets one after the other. But L is not closed. So we fix a
factorization of L at some a > cof μ, and extend only the condition of its closed factor. This is
possible, because we can deal with a whole maximal antichain of the other factor at once
(`exists_uniform_witnesses`).

The cardinals at which the partial orderings in question factor will be called *levels*, and we
treat both cases together. Either τ is inaccessible, and it is a level itself, or τ = μ⁺, and the
levels are unbounded in μ.

In the last section we apply this to the hypothesis on squares of quotients from which coherent
choices are derived in MitchellForcing/LiftingEmbeddings.

## Main definitions

* `PreparedCardinal.LeavesFewAnswers`: fewer than τ questions have fewer than τ possible answers,
  also beside a <τ-closed partial ordering.
* `PreparedCardinal.Levels`: a set of cardinals at which partial orderings are going to factor.

## Main results

* `PreparedCardinal.Levels.leavesFewAnswers`: a partial ordering which factors at all levels leaves
  few possible answers.
* `Iterations.SquareKeepsCofinality.of_cover`: the square of a quotient preserves that the
  cofinality of ξ is at least τ, if the pairs of conditions leave few possible answers.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u
noncomputable section

/-! ### The definition, and Easton's argument

A question about the generic object for Q × L is an element t of a set T, and the answers are
elements of a set D. The relation R q l t d says that the condition (q,l) allows the answer d to the
question t.
-/

namespace TreeProperty.PreparedCardinal
open Posets Iterations
variable {a b τ : Cardinal.{u}} {Q L H X T D : Type u} [Preorder Q] [Preorder L] [Preorder H]
    [Preorder X]

/-- Say that the set A of answers contains witnesses below (q,l) if and only if, whenever an
extension (q',l') of (q,l) allows some answer to t, then (q,l'') allows an answer in A to t, for
some l'' ≤ l'. -/
def Witnesses (R : Q → L → T → D → Prop) (A : Set D) (q : Q) (l : L) : Prop :=
  ∀ q' ≤ q, ∀ l' ≤ l, ∀ t d, R q' l' t d → ∃ l'' ≤ l', ∃ d' ∈ A, R q l'' t d'

/-- Say that L leaves few possible answers if and only if the following is true for every <τ-closed
partial ordering Q. Let fewer than τ questions t ∈ T be given, together with a relation R q l t d as
above which is preserved by extensions of q and l. Then below every condition of Q × L there are a
condition (q,l) and a set A of fewer than τ answers which contains witnesses below (q,l). -/
def LeavesFewAnswers (τ : Cardinal.{u}) (L : Type u) [Preorder L] : Prop :=
  ∀ (Q : Type u) [Preorder Q], IsLtClosed τ Q → ∀ (T D : Type u), #T < τ →
    ∀ R : Q → L → T → D → Prop,
    (∀ {q q' l l' t d}, q' ≤ q → l' ≤ l → R q l t d → R q' l' t d) → ∀ q₀ l₀, ∃ q ≤ q₀, ∃ l ≤ l₀,
      ∃ A : Set D, #A < τ ∧ Witnesses R A q l

section
variable {R : Q → L → T → D → Prop}
    (m : ∀ {q q' l l' t d}, q' ≤ q → l' ≤ l → R q l t d → R q' l' t d)
include m

/-- This remains true for extensions of q and l. -/
theorem Witnesses.down {A : Set D} {q q' : Q} {l l' : L} (w : Witnesses R A q l) (h : q' ≤ q)
    (k : l' ≤ l) : Witnesses R A q' l' := fun r hr y hy t d e ↦
  let ⟨z, hz, d', hd, e'⟩ := w r (hr.trans h) y (hy.trans k) t d e
  ⟨z, hz, d', hd, m h le_rfl e'⟩

/-- Let L factor at b, and let Q be <b-closed. Then fewer than b questions have fewer than b
possible answers. This is Easton's argument. -/
theorem exists_witnesses (F : FactorsUpToProjection b L PUnit.{u+1}) (cl : IsLtClosed b Q)
    (few : #T < b) (q₀ : Q) (l₀ : L) :
    ∃ q ≤ q₀, ∃ l ≤ l₀, ∃ A : Set D, #A < b ∧ Witnesses R A q l := by
  obtain ⟨l, hl, q, hq, A, small, h⟩ := compress_cover F cl few (fun l q _ t d ↦ R q l t d)
    (fun h k _ ↦ m k h) l₀ q₀
  exact ⟨q, hq, l, hl, A, small, fun q' hq' l' hl' t d r ↦
    let ⟨d', hd, l'', k, _, _, r'⟩ := h l' hl' q' hq' ⟨⟩ t d r
    ⟨l'', k, d', hd, r'⟩⟩

/-- Let ϖ be a projection from H × X to L, where H is <a-closed and X has the a-chain condition, for
regular cardinals a ≤ τ. Suppose that there are always fewer than τ answers, if we may extend the
condition of Q × L. Then below every (q₀,h₀) there are q and h for which fewer than τ answers
suffice for all x ∈ X at the same time. -/
theorem exists_uniform_witnesses (reg : τ.IsRegular) (ra : a.IsRegular) (le : a ≤ τ)
    (ϖ : Posets.Projection (H × X) L) (clQ : IsLtClosed a Q) (clH : IsLtClosed a H)
    (cc : ChainCondition a X)
    (few : ∀ q l, ∃ q' ≤ q, ∃ l' ≤ l, ∃ A : Set D, #A < τ ∧ Witnesses R A q' l') (q₀ : Q) (h₀ : H) :
    ∃ q ≤ q₀, ∃ h ≤ h₀, ∃ A : Set D, #A < τ ∧ ∀ x, Witnesses R A q (ϖ (h, x)) := by
  let G (q : Q × H) (x : X) := ∃ A : Set D, #A < τ ∧ Witnesses R A q.1 (ϖ (q.2, x))
  -- We ask for elements y of X for which there are few answers. By Easton's argument there are
  -- fewer than a of them, such that every element of X is compatible with one of them.
  obtain ⟨⟨q, h⟩, ⟨hq, hh⟩, W, small, g⟩ := exists_few_values ra cc (closed_prod clQ clH)
    (T := PUnit.{u+1}) (mk_punit.trans_lt (one_lt_aleph0.trans_le ra.aleph0_le))
    (fun q x _ y ↦ x ≤ y ∧ G q y) (fun {q r _ _ y} l ⟨k, A, s, w⟩ ↦ ⟨k, A, s, w.down (R := R) m l.1
      (ϖ.mono (show (r.2, y) ≤ (q.2, y) from ⟨l.2, le_rfl⟩))⟩) (q₀, h₀)
  choose A sA wA using fun y : {y : W // G (q, h) y} ↦ y.property
  refine ⟨q, hq, h, hh, ⋃ y, A y, (card_iUnion_lt_iff_forall_of_isRegular reg
    (((mk_subtype_le _).trans_lt small).trans_le le)).mpr sA, fun x q' hq' l hl t d r ↦ ?_⟩
  -- Let an answer be allowed below ϖ (h,x). We find an extension for which there are few answers.
  obtain ⟨⟨h', x'⟩, ⟨k, _⟩, e⟩ := ϖ.lift _ _ hl
  obtain ⟨q₁, hq₁, l₁, hl₁, B, sB, wB⟩ := few q' (ϖ (h', x'))
  obtain ⟨⟨h₂, x₂⟩, ⟨k₂, kx⟩, e₂⟩ := ϖ.lift _ _ hl₁
  obtain ⟨y, hy, w, ⟨wy, gy⟩, v, vw, vx⟩ := g (q₁, h₂) ⟨hq₁.trans hq', k₂.trans k⟩ x₂ ⟨⟩ x₂
    ⟨le_rfl, B, sB, wB.down (R := R) m le_rfl e₂⟩
  obtain ⟨l', hl', d', hd, r'⟩ := wA ⟨⟨y, hy⟩, gy⟩ q' hq' (ϖ (h', v))
    (ϖ.mono (show (h', v) ≤ (h, y) from ⟨k, vw.trans wy⟩)) t d
    (m le_rfl ((ϖ.mono (show (h', v) ≤ (h', x') from ⟨le_rfl, vx.trans kx⟩)).trans e) r)
  exact ⟨l', hl'.trans ((ϖ.mono (show (h', v) ≤ (h', x') from ⟨le_rfl, vx.trans kx⟩)).trans e), d',
    mem_iUnion.mpr ⟨_, hd⟩, r'⟩

end

/-! ### Levels

Now we carry out the argument for τ = μ⁺ which has been described in the introduction.
-/

/-- The cardinals at which the partial orderings in question will factor, for a given cardinal τ.
They are inaccessible, and they are at most τ. Either τ itself is one of them, or τ = μ⁺ for a
singular cardinal μ, and there are such cardinals arbitrarily high below μ. -/
structure Levels (τ : Cardinal.{u}) where
  /-- The set of all levels. -/
  set : Set Cardinal.{u}
  high : ∀ b ∈ set, b.IsInaccessible
  le : ∀ b ∈ set, b ≤ τ
  cuts : τ ∈ set ∨ ∃ μ, τ = succ μ ∧ μ.ord.cof < μ ∧ ∀ ν < μ, ∃ b ∈ set, ν < b ∧ b ≤ μ

namespace Levels
variable (𝔟 : Levels τ)

/-- There is a level. -/
theorem nonempty : 𝔟.set.Nonempty := by
  rcases 𝔟.cuts with h | ⟨μ, _, cof, cuts⟩
  · exact ⟨τ, h⟩
  exact (cuts _ cof).imp fun _ h ↦ h.1

include 𝔟 in
/-- It follows that τ is regular. -/
theorem reg : τ.IsRegular := by
  rcases 𝔟.cuts with h | ⟨μ, rfl, cof, cuts⟩
  · exact (𝔟.high τ h).isRegular
  obtain ⟨a, h, _, k⟩ := cuts _ cof
  exact isRegular_succ ((𝔟.high a h).aleph0_lt.le.trans k)

/-- If L factors at all levels, then it leaves few possible answers. -/
theorem leavesFewAnswers (F : ∀ b ∈ 𝔟.set, FactorsUpToProjection b L PUnit.{u+1}) :
    LeavesFewAnswers τ L := by
  intro Q _ cl T D few R m q₀ l₀
  have reg := 𝔟.reg
  rcases 𝔟.cuts with h | ⟨μ, rfl, cof, cuts⟩
  · exact exists_witnesses (R := R) m (F τ h) cl few q₀ l₀
  -- Suppose first that there are fewer than μ questions. Then we use a factorization at a cardinal
  -- b ≤ μ which is larger than the number of questions.
  have key {S : Type u} (f : S → T) (e : #S < μ) (q : Q) (l : L) : ∃ q' ≤ q, ∃ l' ≤ l,
      ∃ A : Set D, #A < succ μ ∧ Witnesses (fun q l s d ↦ R q l (f s) d) A q' l' := by
    obtain ⟨b, hb, u, v⟩ := cuts _ e
    obtain ⟨q', h, l', h', A, s, w⟩ := exists_witnesses (R := fun q l s d ↦ R q l (f s) d) m
      (F b hb) (cl.mono (v.trans (le_succ μ))) u q l
    exact ⟨q', h, l', h', A, s.trans_le (v.trans (le_succ μ)), w⟩
  rcases (lt_succ_iff.mp few).lt_or_eq with e | e
  · exact key id e q₀ l₀
  -- Now suppose that there are μ questions. We divide them into cof μ many sets of size less than
  -- μ, and treat these sets one after the other. For this we fix a factorization at some a > cof μ
  -- and extend the condition of its closed factor.
  obtain ⟨a, ha, cofa, aμ⟩ := cuts _ cof
  have ra := (𝔟.high a ha).isRegular
  have aτ := aμ.trans (le_succ μ)
  obtain ⟨S, -, small, cover⟩ := exists_small_pieces (ra.aleph0_le.trans aμ) e.le
  obtain ⟨H, X, _, _, clH, cc, ϖ, ⟨h₀, x₀⟩, e₀⟩ := (F a ha).cover l₀
  let aim (i : Idx μ.ord.cof) (q : Q × H) : Prop := ∃ A : Set D, #A < succ μ ∧
    ∀ x, Witnesses (fun q l (s : S i) d ↦ R q l s d) A q.1 (ϖ (q.2, x))
  obtain ⟨⟨q, h⟩, ⟨hq, hh⟩, w⟩ := exists_meeting_all (closed_prod (cl.mono aτ) clH).isLtDistributive
    ((mk_ord_toType _).trans_lt cofa) aim (fun i p p' l ⟨A, s, w⟩ ↦ ⟨A, s, fun x ↦
      (w x).down (R := fun q l (s : S i) d ↦ R q l s d) m l.1
        (ϖ.mono (show (p.2, x) ≤ (p'.2, x) from ⟨l.2, le_rfl⟩))⟩)
    (fun i p ↦ by
      obtain ⟨q', hq, h', hh, g⟩ := exists_uniform_witnesses (R := fun q l (s : S i) d ↦ R q l s d)
        m reg ra aτ ϖ (cl.mono aτ) clH ((iso_onto (OrderIso.prodUnique X PUnit.{u+1})).cc cc)
        (key Subtype.val (small i)) p.1 p.2
      exact ⟨(q', h'), ⟨hq, hh⟩, g⟩) (q₀, h₀)
  choose A sA wA using w
  refine ⟨q, hq, ϖ (h, x₀), (ϖ.mono (show (h, x₀) ≤ (h₀, x₀) from ⟨hh, le_rfl⟩)).trans e₀, ⋃ i, A i,
    (card_iUnion_lt_iff_forall_of_isRegular reg
      ((mk_ord_toType _).trans_lt (cof.trans_le (le_succ μ)))).mpr sA,
    fun q' hq' l hl t d r ↦ ?_⟩
  obtain ⟨i, ti⟩ := cover t
  obtain ⟨l', hl', d', hd, r'⟩ := wA i x₀ q' hq' l hl ⟨t, ti⟩ d r
  exact ⟨l', hl', d', mem_iUnion.mpr ⟨i, hd⟩, r'⟩

end Levels

/-! ### The square of a quotient -/

/-- Suppose that the partial ordering of all pairs of conditions of F over one condition of P is
covered by the product of a <τ-closed partial ordering and one which leaves few possible answers.
Then the square of the quotient F/P preserves that the cofinality of ξ is at least τ, for every
regular ξ ≥ τ. -/
theorem _root_.TreeProperty.Iterations.SquareKeepsCofinality.of_cover {ξ : Cardinal.{u}}
    {F P : Type u} [Preorder F] [Preorder P] {ρ : Posets.Projection F P}
    (Ω : Posets.Projection (H × L) (PairsOver ρ)) (on : Ω.HasDenseImage) (cl : IsLtClosed τ H)
    (sp : LeavesFewAnswers τ L) (reg : ξ.IsRegular) (lt : τ ≤ ξ) : SquareKeepsCofinality ρ τ ξ := by
  intro T few D keep u
  obtain ⟨⟨e₀, ℓ₀⟩, h₀⟩ := on u
  -- Fewer than τ questions whose answers are ordinals below ξ have fewer than τ possible answers.
  -- So these are bounded by some n < ξ.
  obtain ⟨e, he, ℓ, hℓ, A, small, h⟩ := sp _ cl T (Idx ξ) few (fun e l x i ↦ D (Ω (e, l)) x i)
    (fun k k' r ↦ keep (Ω.mono ⟨k, k'⟩) r) e₀ ℓ₀
  obtain ⟨n, hn⟩ := exists_strict_bound reg (small.trans_le lt) (Subtype.val : A → Idx ξ)
  refine ⟨Ω (e, ℓ), (Ω.mono ⟨he, hℓ⟩).trans h₀, n, fun v hv x i r ↦ ?_⟩
  obtain ⟨⟨e', ℓ'⟩, ⟨l₁, l₂⟩, k⟩ := Ω.lift (e, ℓ) v hv
  obtain ⟨ℓ'', l₃, j, hj, r'⟩ := h e' l₁ ℓ' l₂ x i (keep k r)
  exact ⟨Ω (e', ℓ''), (Ω.mono (show (e', ℓ'') ≤ (e', ℓ') from ⟨le_rfl, l₃⟩)).trans k, j, hn ⟨j, hj⟩,
    keep (Ω.mono (show (e', ℓ'') ≤ (e, ℓ'') from ⟨l₁, le_rfl⟩)) r'⟩

end TreeProperty.PreparedCardinal
