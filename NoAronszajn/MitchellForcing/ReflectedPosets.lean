module

public import NoAronszajn.Forcing.TwoStepIterations
public import NoAronszajn.LargeCardinals.Measures

/-!
# Names for partial orderings and ultrapowers

Let j be an embedding with critical point ξ which is given by a measure in the ground model. If we
want to lift j to an extension V^P, then we have to force over V^P with what is left of j(P), and we
have to know how closed this partial ordering is. The elements of j(P) are represented by functions
on the set Z on which the measure lives. In this chapter we describe two constructions which take
place in the ultrapower, in terms of such functions.

**The idea.** A name for a partial ordering tells us, for every condition k of P, which inequalities
p ≤ q are forced by k. Suppose that for every point z there is such a relation on a set Y(z), for
those conditions k which are seen at z. (The reader should think of an element z of P_ξ(λ), and of
the conditions in P ∩ z.) Now let p and q be functions such that p(z) and q(z) belong to Y(z). We
say that k forces p ≤ q if and only if k forces p(z) ≤ q(z) at almost every z. This is again a
P-name for a partial ordering, the ultraproduct of the given ones. It is forced to be directed
closed if, at almost every z, there are lower bounds for families of the same size. In both proofs
normality does the work. If something fails, then at almost every z there is a condition which shows
it, and we may assume that this is always the same condition.

The second construction goes in the other direction. Let T be a P-name for a large partial ordering.
For every z we consider the restriction of T to those elements which belong to z, over the
conditions which are seen at z. We shall need this for the lottery preparation of ξ, which has to
anticipate T. Its stages below ξ can offer small partial orderings only, and what they offer at the
point z is the restriction of T. If T is forced to be <ξ-directed closed, then for almost every z
the restriction is forced to be <a(z)-directed closed, where a(z) is the ordinal which represents ξ.
This is what we expect: in the ultrapower the restriction is an isomorphic copy of T itself.

## Main definitions

* `Iterations.UltraproductData`, `Iterations.UltraproductData.ultraproduct`: the ultraproduct of
  names for partial orderings.
* `Iterations.InitialPart.trivialOutside`: the conditions which are trivial outside of an initial
  part.
* `Iterations.PosetName.ReflectsComparison`: the comparison of certain elements can be checked
  inside a set of conditions.
* `Iterations.PosetName.restriction`: the restriction of a name for a partial ordering to a set of
  elements.

## Main results

* `Iterations.UltraproductData.ultraproduct_directedClosed`: directed closure passes to the
  ultraproduct.
* `Iterations.PosetName.detect`: for almost every z the comparison of the elements which belong to z
  can be checked with the conditions which are seen at z.
* `Iterations.restriction_directedClosed`: directed closure passes to the restrictions.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty.Iterations
variable {ξ κ : Cardinal.{u}} {Z P : Type u} [Preorder P] {U : Measure ξ Z}

/-! ### Ultraproducts of names for partial orderings

Suppose that for every point z there is a name for a partial ordering of a set Y(z), over some part
of P which is small and which is seen at z. An element of the ultraproduct is represented by a
function p with p(z) in Y(z), and a condition k of P forces p ≤ q if at almost every z it forces
p(z) ≤ q(z). (Almost every z sees the condition k.) We show that this is a P-name for a partial
ordering. The only property which needs an argument is that what is forced densely below k is forced
by k, and this is where we use that the measure is normal.
-/

/-- The data for an ultraproduct: for every z a set of conditions of P which are seen at z, for
which the measure is fine and normal, and a relation on the set Y(z). Read `le z k x y` as "k forces
x ≤ y at z". -/
structure UltraproductData (U : Measure ξ Z) (P : Type u) [Preorder P] (Y : Z → Type u) where
  seen : Z → Set P
  sort : IsNormalFineFor U seen
  le : ∀ z, P → Y z → Y z → Prop
  refl : ∀ z k x, le z k x x
  trans : ∀ {z k x y w}, le z k x y → le z k y w → le z k x w
  mono : ∀ {k k'}, k' ≤ k → ∀ᶠ z in U, ∀ x y, le z k x y → le z k' x y
  /-- What is forced densely below k, by conditions which are seen at z, is forced by k. -/
  dense : ∀ {z k x y}, k ∈ seen z →
    (∀ k₁ ≤ k, k₁ ∈ seen z → ∃ k₂ ≤ k₁, k₂ ∈ seen z ∧ le z k₂ x y) → le z k x y

namespace UltraproductData
variable {Y : Z → Type u} (G : UltraproductData U P Y)

/-- The ultraproduct, as a P-name for a partial ordering. -/
def ultraproduct : PosetName P (∀ z, Y z) where
  le k p q := ∀ᶠ z in U, G.le z k (p z) (q z)
  refl k p := .of_forall fun z ↦ G.refl z k (p z)
  trans h g := by filter_upwards [h, g] with z a b using G.trans a b
  mono l h := by filter_upwards [G.mono l, h] with z a b using a _ _ b
  dense {k p q} h := by
    by_contra no
    -- If k does not force p ≤ q, then at almost every z some extension k₁ of k shows this, and by
    -- normality it is the same for almost every z. This contradicts the hypothesis.
    obtain ⟨k₁, g⟩ := G.sort.press (fun k₁ z ↦ k₁ ≤ k ∧ ∀ k₂ ≤ k₁, k₂ ∈ G.seen z →
        ¬G.le z k₂ (p z) (q z)) (by
      filter_upwards [Ultrafilter.eventually_not.mpr no, G.sort.fine k] with z n s
      by_contra! all
      exact n (G.dense s fun k₁ l m ↦ all k₁ m l))
    obtain ⟨_, l, _⟩ := g.exists
    obtain ⟨k₂, l₂, e⟩ := h k₁ l
    obtain ⟨z, ⟨_, a⟩, b, c⟩ := (g.and (e.and (G.sort.fine k₂))).exists
    exact a k₂ l₂ c b

/-- Say that there are lower bounds at z for fewer than κ requests if and only if the following
holds. Let fewer than κ elements f(i) of Y(z) be given, which are requested by some conditions. If
the requested elements are directed, as forced by the conditions which are seen at z, then there is
one element w which lies below all of them. -/
def HasLowerBounds (z : Z) (κ : Cardinal.{u}) : Prop :=
  ∀ (I : Type u), #I < κ → ∀ (f : I → Y z) (A : I → P → Prop), KeptByExtensions A →
    (∀ k ∈ G.seen z, ∀ i j, A i k → A j k → ∃ k' ≤ k, k' ∈ G.seen z ∧ ∃ l, A l k' ∧
      G.le z k' (f l) (f i) ∧ G.le z k' (f l) (f j)) →
    ∃ w, ∀ i, ∀ k ∈ G.seen z, A i k → G.le z k w (f i)

/-- Let κ ≤ ξ. If for every c < κ there are lower bounds for at most c requests at almost every z,
then the ultraproduct is forced to be <κ-directed closed. -/
theorem ultraproduct_directedClosed [∀ z, Nonempty (Y z)] (inf : ℵ₀ ≤ ξ) (le : κ ≤ ξ)
    (high : ∀ c < κ, ∀ᶠ z in U, G.HasLowerBounds z (succ c)) :
    G.ultraproduct.IsDirectedClosed κ := by
  intro I few f A mono act
  have few' := few.trans_le le
  -- Two requested functions have a common lower bound which is requested as well. We fix witnesses
  -- K and L for this.
  have wit (k : P) (i j : I) : ∃ k' ≤ k, ∃ l, A i k → A j k → A l k' ∧
      G.ultraproduct.le k' (f l) (f i) ∧ G.ultraproduct.le k' (f l) (f j) := by
    by_cases h : A i k ∧ A j k
    · obtain ⟨k', l, m, a, b, c⟩ := act k i j h.1 h.2
      exact ⟨k', l, m, fun _ _ ↦ ⟨a, b, c⟩⟩
    exact ⟨k, le_rfl, i, fun a b ↦ (h ⟨a, b⟩).elim⟩
  choose K hK L hL using wit
  -- For almost every z these witnesses are correct at z, for all conditions which are seen at z.
  -- This is a diagonal intersection.
  have good : ∀ᶠ z in U, ∀ k ∈ G.seen z, ∀ e : I × I, K k e.1 e.2 ∈ G.seen z ∧
      (A e.1 k → A e.2 k → G.le z (K k e.1 e.2) (f (L k e.1 e.2) z) (f e.1 z) ∧
        G.le z (K k e.1 e.2) (f (L k e.1 e.2) z) (f e.2 z)) := by
    refine G.sort.diag fun k ↦ U.complete (prod_small inf few' few') fun e ↦
      (G.sort.fine _).and ?_
    by_cases h : A e.1 k ∧ A e.2 k
    · obtain ⟨_, b, c⟩ := hL k e.1 e.2 h.1 h.2
      filter_upwards [b, c] with z b c _ _ using ⟨b, c⟩
    exact .of_forall fun z a b ↦ (h ⟨a, b⟩).elim
  refine ⟨fun z ↦ Classical.epsilon fun w ↦ ∀ i, ∀ k ∈ G.seen z, A i k → G.le z k w (f i z),
    fun i k a ↦ ?_⟩
  filter_upwards [high _ few, good, G.sort.fine k] with z h g s
  exact Classical.epsilon_spec (h I (lt_succ _) (fun i ↦ f i z) A mono fun k s i j a b ↦
    ⟨_, hK k i j, (g k s (i, j)).1, _, (hL k i j a b).1, (g k s (i, j)).2 a b⟩) i k s a

end UltraproductData

/-! ### The restriction of a name to small sets

Let T be a C-name for a partial ordering of X. For every z let an initial part S(z) of C and a set
b(z) ⊆ X be given, such that the measure is fine and normal for them. We consider the restriction of
T to b(z), over S(z). Is it again a name for a partial ordering, and is it directed closed? Two laws
are in danger: what holds densely below a condition should hold at the condition, and directed
families should have lower bounds. For given elements of X and given conditions one further
condition of C settles the matter, and it belongs to almost every z. So the first law holds for
almost every z.

Let us turn to the second law. Suppose that at almost every z there is a directed family of elements
of b(z), with fewer than a(z) members, which has no lower bound. By normality the members of the
family are the same for almost every z. The name for the set of those indices which are requested
cannot be pressed down, but we can take its limit along the measure: whether the index i is
requested at a given condition is settled for almost every z in the same way. So we get one directed
family over C. It has a lower bound w in T, and w belongs to almost every b(z), a contradiction.
-/

section
variable {C X S₀ : Type u} [Preorder C] [Preorder S₀]

/-- The conditions of C which are trivial outside of an initial part. -/
def InitialPart.trivialOutside (e : InitialPart S₀ C) : Set C := range e.put

/-- A condition is trivial outside of the initial part if and only if it is the canonical extension
of its restriction. -/
theorem InitialPart.in_range {e : InitialPart S₀ C} {c : C} :
    c ∈ e.trivialOutside ↔ e.put (e.take c) = c :=
  ⟨fun ⟨p, h⟩ ↦ h ▸ congrArg e.put (e.read p), fun h ↦ ⟨_, h⟩⟩

/-- Conditions of the initial part are compared as in C. -/
theorem InitialPart.put_le (e : InitialPart S₀ C) {p q : S₀} : e.put p ≤ e.put q ↔ p ≤ q := by
  rw [e.iff, e.read]

/-- For elements of B and conditions in D₀, the comparison can be checked inside D₀: if x ≤ y holds
densely below c in the sense of D₀, then it holds at c. -/
def PosetName.ReflectsComparison (T : PosetName C X) (D₀ : Set C) (B : Set X) : Prop :=
  ∀ c ∈ D₀, ∀ x ∈ B, ∀ y ∈ B, (∀ p ∈ D₀, p ≤ c → ∃ q ∈ D₀, q ≤ p ∧ T.le q x y) → T.le c x y

/-- For almost every z the comparison of elements of b(z) can be checked inside the set d(z) of
conditions. -/
theorem PosetName.detect (T : PosetName C X) {d : Z → Set C} {b : Z → Set X}
    (N : IsNormalFineFor U d) (M : IsNormalFineFor U b) :
    ∀ᶠ z in U, T.ReflectsComparison (d z) (b z) := by
  refine ((N.prod (M.prod M)).diag (R := fun a z ↦ (∀ p ∈ d z, p ≤ a.1 → ∃ q ∈ d z, q ≤ p ∧
    T.le q a.2.1 a.2.2) → T.le a.1 a.2.1 a.2.2) fun a ↦ ?_).mono
      fun z g c l x a y k ↦ g (c, x, y) ⟨l, a, k⟩
  -- If the comparison fails at c, then it fails at all conditions below some p ≤ c.
  by_cases e : T.le a.1 a.2.1 a.2.2
  · exact .of_forall fun _ _ ↦ e
  obtain ⟨p, hp, g⟩ : ∃ p ≤ a.1, ∀ q ≤ p, ¬T.le q a.2.1 a.2.2 := by
    by_contra! t
    exact e (T.dense t)
  filter_upwards [N.fine p] with z m f
  obtain ⟨q, _, l, t⟩ := f p m hp
  exact (g q l t).elim

/-- The restriction of T to a set B of elements, as a name over an initial part of C, where the
comparison of these elements can be checked inside this initial part. -/
def PosetName.restriction (T : PosetName C X) (e : InitialPart S₀ C) (B : Set X)
    (d : T.ReflectsComparison e.trivialOutside B) : PosetName S₀ B where
  le p x y := T.le (e.put p) x.val y.val
  refl _ _ := T.refl _ _
  trans := T.trans
  mono l := T.mono (e.mono l)
  dense {p x y} f := d (e.put p) ⟨p, rfl⟩ _ x.property _ y.property (by
    rintro _ ⟨q, rfl⟩ l
    obtain ⟨r, k, g⟩ := f _ (e.put_le.mp l)
    exact ⟨_, ⟨r, rfl⟩, e.mono k, g⟩)

/-- Let the measure be fine and normal for the ordinals below a(z) < ξ, for the sets of conditions
which belong to the initial parts S(z), and for the sets b(z) ⊆ X, and let T be forced to be
<ξ-directed closed. Then, for almost every z, the restriction of T to b(z) is a name over S(z) for a
partial ordering, and it is forced to be <a(z)-directed closed. -/
theorem restriction_directedClosed (T : PosetName C X) {S : Z → Type u} [∀ z, Preorder (S z)]
    {e : ∀ z, InitialPart (S z) C} {b : Z → Set X} {a : Z → Idx ξ}
    (points : IsNormalFineFor U fun z ↦ Iio (a z))
    (N : IsNormalFineFor U fun z ↦ (e z).trivialOutside) (M : IsNormalFineFor U b) (pos : 0 < ξ)
    (cl : T.IsDirectedClosed ξ) :
    ∀ᶠ z in U, ∃ d, (T.restriction (e z) (b z) d).IsDirectedClosed #(Iio (a z)) := by
  -- Suppose that this is not true. Then for almost every z there is a directed family without a
  -- lower bound, indexed by the ordinals below some x < a(z). We regard it as a family f of
  -- elements of X with a name A over C.
  by_contra no
  obtain ⟨x₀, _⟩ := cl PEmpty ((mk_eq_zero _).trans_lt pos) PEmpty.elim (fun i ↦ i.elim)
    (fun i ↦ i.elim) fun _ i ↦ i.elim
  let Bad (x : Idx ξ) (z : Z) (q : (Iio x → X) × (Iio x → C → Prop)) : Prop :=
    (∀ i, q.1 i ∈ b z) ∧
    (∀ i, ∀ c ∈ (e z).trivialOutside, ∀ d ∈ (e z).trivialOutside, d ≤ c → q.2 i c → q.2 i d) ∧
    (∀ c ∈ (e z).trivialOutside, ∀ i j, q.2 i c → q.2 j c → ∃ d ∈ (e z).trivialOutside, d ≤ c ∧
      ∃ k, q.2 k d ∧ T.le d (q.1 k) (q.1 i) ∧ T.le d (q.1 k) (q.1 j)) ∧
    ∀ w ∈ b z, ∃ c ∈ (e z).trivialOutside, ∃ i, q.2 i c ∧ ¬T.le c w (q.1 i)
  obtain ⟨x, h⟩ := points.press (fun x z ↦ ∃ q, Bad x z q) (by
    filter_upwards [Ultrafilter.eventually_not.mpr no, T.detect N M, M.fine x₀] with z n d hx
    have n := not_exists.mp n d
    unfold PosetName.IsDirectedClosed at n
    push Not at n
    obtain ⟨I, few, f, A, keep, act, n⟩ := n
    obtain ⟨i₀, _⟩ := n ⟨x₀, hx⟩
    obtain ⟨x, lx, l⟩ := exists_initial_segment _ few
    obtain ⟨g⟩ := (Cardinal.le_def _ _).mp (l.trans (mk_le_mk_of_subset inter_subset_right))
    have _ : Nonempty I := ⟨i₀⟩
    have on := Function.invFun_surjective g.injective
    refine ⟨x, lx, (fun i ↦ (f (Function.invFun g i)).val, fun i c ↦
      A (Function.invFun g i) ((e z).take c)), fun i ↦ (f _).property, ?_, ?_, fun w hw ↦ ?_⟩
    · exact fun i c _ d _ l h ↦ keep _ ((e z).take.mono l) h
    · rintro _ ⟨p, rfl⟩ i j hi hj
      dsimp only at hi hj ⊢
      rw [(e z).read] at hi hj
      obtain ⟨q, l, k, hk, u, v⟩ := act p _ _ hi hj
      obtain ⟨k, rfl⟩ := on k
      exact ⟨_, ⟨q, rfl⟩, (e z).mono l, k, ((e z).read q).symm ▸ hk, u, v⟩
    obtain ⟨i, p, hi, n⟩ := n ⟨w, hw⟩
    obtain ⟨i, rfl⟩ := on i
    exact ⟨_, ⟨p, rfl⟩, i, by dsimp only; rwa [(e z).read], n⟩)
  have small := mk_predecessors_lt ξ x
  have _ : Nonempty ((Iio x → X) × (Iio x → C → Prop)) := ⟨(fun _ ↦ x₀, fun _ _ ↦ True)⟩
  -- The elements f(z)(i) are the same for almost every z, and we take the limit B of the names.
  obtain ⟨q, hq⟩ := h.choice
  choose f hf using fun i ↦ M.press (fun x z ↦ (q z).1 i = x) (hq.mono fun z h ↦ ⟨_, h.1 i, rfl⟩)
  have hf := U.complete small hf
  let B (i : Iio x) (c : C) : Prop := ∀ᶠ z in U, (q z).2 i c
  -- By assumption the limit has a lower bound w. But w belongs to almost every b(z), and the
  -- failure of w is the same for almost every z, a contradiction.
  obtain ⟨w, hw⟩ := cl (Iio x) small f B (fun i c d l h ↦ by
    filter_upwards [h, hq, N.fine c, N.fine d] with z h k hc hd using k.2.1 i c hc d hd l h)
    fun c i j hi hj ↦ by
      obtain ⟨d, h⟩ := N.press (fun d z ↦ ∃ k, d ≤ c ∧ (q z).2 k d ∧ T.le d (f k) (f i) ∧
        T.le d (f k) (f j)) (by
          filter_upwards [hi, hj, hq, N.fine c, hf] with z hi hj h hc hf
          obtain ⟨d, hd, l, k, hk, u, v⟩ := h.2.2.1 c hc i j hi hj
          rw [hf, hf] at u v
          exact ⟨d, hd, k, l, hk, u, v⟩)
      obtain ⟨k, h⟩ := U.select small h
      obtain ⟨_, l, _, u, v⟩ := h.exists
      exact ⟨d, l, k, h.mono fun _ h ↦ h.2.1, u, v⟩
  obtain ⟨c, h⟩ := N.press (fun c z ↦ ∃ i, (q z).2 i c ∧ ¬T.le c w (f i)) (by
    filter_upwards [hq, M.fine w, hf] with z h m hf
    obtain ⟨c, hc, i, hi, n⟩ := h.2.2.2 w m
    exact ⟨c, hc, i, hi, hf i ▸ n⟩)
  obtain ⟨i, h⟩ := U.select small h
  exact h.exists.choose_spec.2 (hw i c (h.mono fun _ h ↦ h.1))

end

end TreeProperty.Iterations
