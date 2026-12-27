module

public import NoAronszajn.Forcing.BranchLemmas

/-!
# The closed rest of an iteration

The Mitchell-type forcing M(β,τ,ξ), which will be defined in MitchellForcing/TheForcing, turns an
inaccessible cardinal ξ into the successor of a regular cardinal τ, and if ξ is sufficiently
supercompact, then the tree property holds at ξ afterwards. Does it still hold at ξ when we force
further? There is every reason to worry. The forcing which comes later may add a new tree of height
ξ, and nothing so far says that this tree has a branch. One remedy would be a preparation in the
style of Laver, which makes the supercompactness of ξ indestructible. We proceed differently: the
rest of the forcing takes part in the argument from the start.

Fortunately this is not necessary for the whole rest. Let δ > ξ be the next cardinal at which the
tree property is to hold. We divide the whole forcing F into a part P which has the δ-c.c. and into
the steps which are <δ-closed. By Easton's lemma the latter add no new sequences of length less than
δ to V^P. A tree of height ξ < δ with small levels is given by such a sequence, and so it belongs to
V^P. If it has a cofinal branch in V^P, then it has one in V^F. In this chapter we prove this simple
fact for two principles, the tree property for systems and coherent choices. So only the part P has
to take part in the argument, and it is treated in PreparedCardinals/PrinciplesAtAPreparedCardinal.

**The idea.** We have to say the same in terms of conditions. A system in V^F is given by properties
of conditions of F: a condition decides that x is a node, or that x lies below y in one of the
relations. For each of these properties there is a name for its truth value. As F adds no new
sequences, there is a condition r of F below which these truth values are given by P-names. So below
r every one of these properties is forced by conditions of P, and this gives us a P-name for the
system. We take a branch of it in V^P and read it as a branch in V^F.

## Main definitions

* `ForcesBelow`: a condition of P forces a property of the conditions of F.

## Main results

* `exists_forcesBelow`: if F adds no new sequences of length less than d to V^P, then fewer than d
  properties of the conditions of F are forced by conditions of P, below some condition of F.
* `treePropertyForSystems_of_addsNoSequences`, `coherentChoicesAt_of_addsNoSequences`: the tree
  property for systems and coherent choices at (τ,ξ), where τ, ξ < d, pass from V^P to V^F.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty
open Posets Iterations

/-! ### Properties which are decided in the smaller model

Let π be a projection from F to P. A property of conditions of F which is kept if the condition is
extended is the same as a truth value in V^F. So a family of fewer than d such properties is a short
sequence of truth values. If F adds no new sequences of length less than d to V^P, then it lies in
V^P. In terms of conditions this means the following. There is a condition r of F such that below r
all these properties are forced by conditions of P.
-/

section
variable {d τ ξ : Cardinal.{u}} {P F I J : Type u} [Preorder P] [Preorder F] {π : Projection F P}

/-- Let A be a property of conditions of F, and let r be a condition of F. Say that p forces A below
r if and only if p forces that π(r) belongs to the generic filter for P, and every condition below r
which is projected below p has an extension with the property A. -/
def ForcesBelow (π : Projection F P) (r : F) (A : F → Prop) (p : P) : Prop :=
  (∀ s ≤ p, ∃ q ≤ r, π q ≤ s) ∧ ∀ q ≤ r, π q ≤ p → ∃ t ≤ q, A t

namespace ForcesBelow
variable {r : F} {A A' : F → Prop} {p : P}

/-- Extensions of p force A, too. -/
theorem mono (h : ForcesBelow π r A p) {q : P} (l : q ≤ p) : ForcesBelow π r A q :=
  ⟨fun s k ↦ h.1 s (k.trans l), fun u hu k ↦ h.2 u hu (k.trans l)⟩

/-- What is forced densely below p is forced by p. -/
theorem closed (h : ∀ q ≤ p, ∃ s ≤ q, ForcesBelow π r A s) : ForcesBelow π r A p := by
  refine ⟨fun s l ↦ ?_, fun q hq l ↦ ?_⟩
  · obtain ⟨t, k, g⟩ := h s l
    obtain ⟨q, hq, e⟩ := g.1 t le_rfl
    exact ⟨q, hq, e.trans k⟩
  obtain ⟨s, k, g⟩ := h _ l
  obtain ⟨t, ht, e⟩ := π.lift _ _ k
  obtain ⟨u, hu, a⟩ := g.2 t (ht.trans hq) e
  exact ⟨u, hu.trans ht, a⟩

/-- If p forces two properties below r, and if every condition which has both of them has the
property C, then p forces C below r. -/
theorem two {C : F → Prop} (keep : ∀ {q t}, t ≤ q → A q → A t) (h : ForcesBelow π r A p)
    (h' : ForcesBelow π r A' p) (c : ∀ {t}, A t → A' t → C t) : ForcesBelow π r C p := by
  refine ⟨h.1, fun q hq l ↦ ?_⟩
  obtain ⟨t, ht, a⟩ := h.2 q hq l
  obtain ⟨u, hu, b⟩ := h'.2 t (ht.trans hq) ((π.mono ht).trans l)
  exact ⟨u, hu.trans ht, c (keep hu a) b⟩

/-- If p forces A below r, then some condition below r which is projected below p has the property
A. -/
theorem exists_le (h : ForcesBelow π r A p) : ∃ q ≤ r, π q ≤ p ∧ A q := by
  obtain ⟨q, hq, l⟩ := h.1 p le_rfl
  obtain ⟨t, ht, a⟩ := h.2 q hq l
  exact ⟨t, ht.trans hq, (π.mono ht).trans l, a⟩

end ForcesBelow

/-- Suppose that F adds no new sequences of length less than d to V^P, and let fewer than d
properties of conditions of F be given which are kept under extensions. Then below every condition
of F there is r such that the following holds. If a condition below r has one of the properties,
then some extension is projected to a condition which forces this property below r. -/
theorem exists_forcesBelow (h : AddsNoSequences π d) (few : #I < d) (A : I → F → Prop)
    (keep : ∀ {i p q}, q ≤ p → A i p → A i q) (p : F) :
    ∃ r ≤ p, ∀ i, ∀ q ≤ r, A i q → ∃ t ≤ q, ForcesBelow π r (A i) (π t) := by
  let code (i : I) (q : F) (f : ULift.{u} Bool) := if f.down then A i q else ∀ t ≤ q, ¬ A i t
  -- For each i let f i be the F-name for the truth value of the property i.
  have one (i : I) : ∃ m : ElementName F (ULift.{u} Bool), ∀ c x, m.read c x → code i c x := by
    refine ElementName.choose_mono (code i) (fun c ↦ ?_) ?_
    · by_cases v : ∃ q ≤ c, A i q
      · obtain ⟨q, l, k⟩ := v
        exact ⟨q, l, ⟨true⟩, k⟩
      push Not at v
      exact ⟨c, le_rfl, ⟨false⟩, v⟩
    rintro _ _ ⟨_|_⟩ e k
    · exact fun t v ↦ k t (v.trans e)
    exact keep e k
  choose f hf using one
  -- Below some r the names f i have the same values as some P-names g i.
  obtain ⟨r, l, g, same⟩ := h _ _ few f p
  refine ⟨r, l, fun i q hq a ↦ ?_⟩
  obtain ⟨s, hs, y, ys⟩ := (g i).dense (π q)
  obtain ⟨t, ht, k⟩ := π.lift _ _ hs
  -- The value of g i at t is "true", since t has the property i.
  obtain ⟨z, hz, x, m⟩ := (f i).dense t
  obtain rfl := same i z (hz.trans (ht.trans hq)) _ _ m ((g i).mono ((π.mono hz).trans k) ys)
  obtain ⟨_|_⟩ := x
  · exact (hf i z _ m z le_rfl (keep (hz.trans ht) a)).elim
  refine ⟨t, ht, fun s l ↦ ?_, fun u hu e ↦ ?_⟩
  · obtain ⟨v, hv, e⟩ := π.lift _ _ l
    exact ⟨v, hv.trans (ht.trans hq), e⟩
  obtain ⟨w, hw, x, m⟩ := (f i).dense u
  obtain rfl := same i w (hw.trans hu) _ _ m ((g i).mono ((π.mono hw).trans (e.trans k)) ys)
  exact ⟨w, hw, hf i _ _ m⟩

/-! ### The two principles

A system of height ξ and width τ, with fewer than τ relations, is given by fewer than d truth values
if τ and ξ are smaller than d. So we obtain a P-name for it, below a condition r of F. For coherent
choices the argument is the same.
-/

/-- Let F add no new sequences of length less than d to V^P, where d is infinite and τ, ξ < d. If
V^P has the tree property for systems at (τ,ξ), then so does V^F. -/
theorem treePropertyForSystems_of_addsNoSequences (h : AddsNoSequences π d) (inf : ℵ₀ ≤ d)
    (td : τ < d) (xd : ξ < d) (s : TreePropertyForSystems P τ ξ) :
    TreePropertyForSystems F τ ξ := by
  intro J few T
  have z : #(SystemNode τ ξ) < d :=
    prod_small inf ((mk_ord_toType _).trans_lt xd) ((mk_ord_toType _).trans_lt td)
  let A : SystemNode τ ξ ⊕ (J × SystemNode τ ξ × SystemNode τ ξ) → F → Prop
    | .inl x, q => T.present q x
    | .inr (j, x, y), q => T.R q j x y
  obtain ⟨r, hr, key⟩ := exists_forcesBelow h (by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt inf z (prod_small inf (few.trans td) (prod_small inf z z))) A
    (fun {i p q} l ↦ match i with
      | .inl _ => T.keep l
      | .inr _ => T.mono l) T.root
  -- The P-name S is what is forced below r.
  let S : SystemName P τ ξ J := {
    root := π r
    present p x := ForcesBelow π r (T.present · x) p
    R p j x y := ForcesBelow π r (T.R · j x y) p
    keep l h := h.mono l
    mono l h := h.mono l
    level p l i := by
      obtain ⟨q, hq, l⟩ := π.lift r p l
      obtain ⟨v, hv, x, a⟩ := T.level q (hq.trans hr) i
      obtain ⟨t, ht, k⟩ := key (.inl (i, x)) v (hv.trans hq) a
      exact ⟨π t, (π.mono (ht.trans hv)).trans l, x, k⟩
    pred := by
      rintro p i y lt h
      obtain ⟨q, hq, l, a⟩ := h.exists_le
      obtain ⟨v, hv, j, x, b⟩ := T.pred lt a
      obtain ⟨t, ht, k⟩ := key (.inr (j, (i, x), y)) v (hv.trans hq) b
      exact ⟨π t, (π.mono (ht.trans hv)).trans l, j, x, k⟩
    trans h k := h.two T.mono k T.trans
    tree h k := by
      obtain ⟨_, _, _, a, b⟩ := (h.two T.mono k And.intro).exists_le
      exact ⟨(T.tree a b).1, fun lt ↦ h.two T.mono k fun a b ↦ (T.tree a b).2 lt⟩ }
  obtain ⟨q, hq, j, ⟨L⟩⟩ := s J few S
  obtain ⟨u, hu, l⟩ := π.lift r _ hq
  refine ⟨u, hu.trans hr, j, ⟨fun v x ↦ v ≤ u ∧ L.live (π v) x,
    fun k h ↦ ⟨k.trans h.1, L.mono (π.mono k) h.2⟩, fun v hv i ↦ ?_, ?_⟩⟩
  · obtain ⟨t, ht, x, lt, a⟩ := L.high (π v) ((π.mono hv).trans l) i
    obtain ⟨w, hw, k⟩ := π.lift _ _ ht
    exact ⟨w, hw, x, lt, hw.trans hv, L.mono k a⟩
  rintro v x y ⟨hv, a⟩ ⟨_, b⟩
  obtain ⟨t, ht, z, a, b⟩ := L.joint a b
  obtain ⟨w, hw, k⟩ := π.lift _ _ ht
  obtain ⟨t, ht, e⟩ := (a.two T.mono b And.intro).2 w (hw.trans (hv.trans hu)) k
  exact ⟨t, ht.trans hw, z, e⟩

/-- Under the same assumptions coherent choices at (τ,ξ) pass from V^P to V^F. -/
theorem coherentChoicesAt_of_addsNoSequences (h : AddsNoSequences π d) (inf : ℵ₀ ≤ d)
    (td : τ < d) (xd : ξ < d) (s : CoherentChoicesAt P τ ξ) : CoherentChoicesAt F τ ξ := by
  intro J few T p
  have z : #(Idx ξ) < d := (mk_ord_toType _).trans_lt xd
  obtain ⟨r, hr, key⟩ := exists_forcesBelow h (I := J × Idx ξ × Idx ξ)
    (prod_small inf (few.trans td) (prod_small inf z z))
    (fun i q ↦ T.edge q i.1 i.2.1 i.2.2) (fun l ↦ T.mono l) p
  let S : TreelikeRelations P J ξ := {
    edge p x i j := ForcesBelow π r (T.edge · x i j) p
    mono l h := h.mono l
    closed := .closed
    tree lo up h k := h.two T.mono k (T.tree lo up) }
  obtain ⟨q, hq, ⟨L⟩⟩ := s J few S (π r)
  obtain ⟨u, hu, l⟩ := π.lift r _ hq
  refine ⟨u, hu.trans hr, ⟨L.start, fun v i x ↦ v ≤ u ∧ L.live (π v) i x,
    fun k h ↦ ⟨k.trans h.1, L.keep (π.mono k) h.2⟩, fun v hv i hi ↦ ?_, ?_⟩⟩
  · obtain ⟨t, ht, Y, inc, a⟩ := L.large (π v) ((π.mono hv).trans l) i hi
    obtain ⟨w, hw, k⟩ := π.lift _ _ ht
    refine ⟨w, hw, Y, inc, fun w' hw' x b ↦ ?_⟩
    -- The finitely many relations between these pairs are forced by the projection of an extension.
    have low := (hw'.trans hw).trans hv
    obtain ⟨v', hv', c⟩ : ∃ v' ≤ w', S.ForcesPairs Y (π v') x := by
      clear inc a
      induction Y using Finset.induction_on with
      | empty => exact ⟨w', le_rfl, fun z h ↦ (Finset.notMem_empty z h).elim⟩
      | insert z Y _ ih =>
        obtain ⟨v', hv', c⟩ := ih fun y h ↦ b y (Finset.mem_insert_of_mem h)
        obtain ⟨t, ht, e⟩ := key (x, z) v' (hv'.trans (low.trans hu))
          (T.mono hv' (b z (Finset.mem_insert_self z Y)))
        exact ⟨t, ht.trans hv', fun y h ↦ (Finset.mem_insert.mp h).elim (fun e' ↦ e' ▸ e)
          fun h ↦ (c y h).mono (π.mono ht)⟩
    obtain ⟨o, ho, live⟩ := a (π v') ((π.mono (hv'.trans hw')).trans k) x c
    obtain ⟨m, hm, e⟩ := π.lift _ _ ho
    exact ⟨m, hm.trans hv', (hm.trans hv').trans low, L.keep e live⟩
  rintro v i j x hv lo lt ⟨_, a⟩ ⟨_, b⟩
  exact T.closed fun q hq ↦ (L.agree ((π.mono hv).trans l) lo lt a b).2 q (hq.trans (hv.trans hu))
    (π.mono hq)

end

end TreeProperty
