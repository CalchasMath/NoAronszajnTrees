module

public import NoAronszajn.ModelsOfZFC.ElementarySetTheory

/-!
# The heights of the nodes of a tree

In the statement a tree is a set T with a partial ordering R in which the predecessors of every node
are well-ordered, and the height of a node is the ordinal which is isomorphic to the set of its
predecessors. We collect what we have to know about heights, in an arbitrary model of ZFC.

First, the height of a node is unique, since an isomorphism between two ordinals is the identity.
Secondly, consider the isomorphism which counts the predecessors of a node t. It sends every
predecessor of t to its own height. Hence t has a predecessor at every smaller height, and two
predecessors of t are compared in the same way as their heights. Finally we show how one obtains a
cofinal branch. It suffices to have a linearly ordered set F of nodes whose heights are unbounded.
For then the nodes which lie below some member of F, or are equal to it, form a cofinal branch.

The definition of the height mentions the set of the predecessors. In the proofs it is easier to
work with the isomorphism alone; this is the notion `Counts`.

## Main definitions

* `Counts`: a set of ordered pairs is an isomorphism of the predecessors of a node with an ordinal.

## Main results

* `ZFC.height_unique`, `ZFC.exists_pred_of_height`, `ZFC.compare_preds`: the three facts on heights.
* `ZFC.exists_cofinalBranch`: from a linearly ordered set of nodes to a cofinal branch.
-/

@[expose] public section

namespace NoAronszajn
open OneFormula

/-- The set f is an isomorphism of the set of the predecessors of t, ordered by R, with the ordinal
a. -/
structure Counts {M : Type*} (E : M → M → Prop) (T R t a f : M) : Prop where
  dom : ∀ {x b}, Rel E f x b → E x T ∧ Rel E R x t ∧ E b a
  total : ∀ {x}, E x T → Rel E R x t → ∃ b, Rel E f x b
  onto : ∀ {b}, E b a → ∃ x, Rel E f x b
  fn : ∀ {x b c}, Rel E f x b → Rel E f x c → b = c
  inj : ∀ {x y b}, Rel E f x b → Rel E f y b → x = y
  iso : ∀ {x y b c}, Rel E f x b → Rel E f y c → (Rel E R x y ↔ E b c)

namespace ZFC
variable {M : Type*} {E : M → M → Prop} {T R k t a b c f g x y s : M} (z : ZFC E)
include z

/-! ### Heights

We compare the definition of the height with the notion `Counts`. Then we prove that the height of a
node is unique, that a node has a predecessor at every smaller height, and that two predecessors of
a node are compared in the same way as their heights.
-/

/-- If the node t has the height a, then the set of its predecessors is isomorphic to a. -/
theorem exists_counts (h : HasHeight E T R t a) : ∃ f, Counts E T R t a f := by
  obtain ⟨-, p, f, hp, hf, iso⟩ := h
  have m {x b} (k : Rel E f x b) := z.function_mem hf.1 k
  exact ⟨f, fun k ↦ ⟨((hp _).mp (m k).1).1, ((hp _).mp (m k).1).2, (m k).2⟩,
    fun hx kx ↦ (hf.1.2 _ ((hp _).mpr ⟨hx, kx⟩)).exists, fun hb ↦ (hf.2 _ hb).exists,
    fun k l ↦ (hf.1.2 _ (m k).1).unique k l, fun k l ↦ (hf.2 _ (m k).2).unique k l,
    fun k l ↦ iso _ _ _ _ k l⟩

/-- If a is an ordinal, and if the set of the predecessors of t is isomorphic to a, then t has the
height a. -/
theorem hasHeight_of_counts (oa : IsOrdinal E a) (h : Counts E T R t a f) :
    HasHeight E T R t a := by
  obtain ⟨p, hp⟩ := z.sep ![R, t] (P := fun q x ↦ Rel E (q 0) x (q 1))
    (by one_formula [rel _ _ _]) T
  obtain ⟨g, g₁, g₂⟩ := z.graph ![f] (P := fun q x y ↦ Rel E (q 0) x y)
    (by one_formula [rel _ _ _]) p a
  have e {x b} : Rel E g x b ↔ Rel E f x b := by
    rw [g₂]
    exact ⟨fun h ↦ h.2.2, fun k ↦ ⟨(hp x).mpr ⟨(h.dom k).1, (h.dom k).2.1⟩, (h.dom k).2.2, k⟩⟩
  refine ⟨oa, p, g, hp, ⟨⟨g₁, fun x hx ↦ ?_⟩, fun b hb ↦ ?_⟩,
    fun x y b c k l ↦ h.iso (e.mp k) (e.mp l)⟩
  · obtain ⟨b, hb⟩ := h.total ((hp x).mp hx).1 ((hp x).mp hx).2
    exact ⟨b, e.mpr hb, fun c hc ↦ h.fn (e.mp hc) hb⟩
  obtain ⟨x, hx⟩ := h.onto hb
  exact ⟨x, e.mpr hx, fun y hy ↦ h.inj (e.mp hy) hx⟩

/-- Two isomorphisms of the predecessors of t with ordinals have the same values. -/
theorem counts_eq (oa : IsOrdinal E a) (ob : IsOrdinal E b) (h : Counts E T R t a f)
    (l : Counts E T R t b g) : ∀ {s x y}, Rel E f s x → Rel E g s y → x = y := by
  -- Let x be the least counterexample among the values of f, and let y be the corresponding value
  -- of g. Then x and y have the same elements.
  by_contra! ex
  obtain ⟨s, x, y, hx, hy, ne⟩ := ex
  obtain ⟨x, xa, ⟨s, y, hx, hy, ne⟩, least⟩ := z.least ![f, g]
    (P := fun q x ↦ ∃ s y, Rel E (q 0) s x ∧ Rel E (q 1) s y ∧ ¬x = y)
    (by one_formula [rel _ _ _]) a
    ⟨x, (h.dom hx).2.2, s, y, hx, hy, ne⟩
  refine ne (z.ext fun u ↦ ⟨fun ux ↦ ?_, fun uy ↦ ?_⟩)
  · have ua := oa.1 x xa u ux
    obtain ⟨v, hv⟩ := h.onto ua
    obtain ⟨w, hw⟩ := l.total (h.dom hv).1 (h.dom hv).2.1
    obtain rfl : u = w := by_contra fun n ↦ least u ua ⟨v, w, hv, hw, n⟩ ux
    exact (l.iso hw hy).mp ((h.iso hv hx).mpr ux)
  have ub := ob.1 y (l.dom hy).2.2 u uy
  obtain ⟨v, hv⟩ := l.onto ub
  obtain ⟨w, hw⟩ := h.total (l.dom hv).1 (l.dom hv).2.1
  have wx : E w x := (h.iso hw hx).mp ((l.iso hv hy).mpr uy)
  obtain rfl : w = u := by_contra fun n ↦ least w (h.dom hw).2.2 ⟨v, u, hw, hv, n⟩ wx
  exact wx

/-- The height of a node is unique. -/
theorem height_unique (h : HasHeight E T R t a) (l : HasHeight E T R t b) : a = b := by
  have sub {a b} (h : HasHeight E T R t a) (l : HasHeight E T R t b) {u} (hu : E u a) : E u b := by
    obtain ⟨f, hf⟩ := z.exists_counts h
    obtain ⟨g, hg⟩ := z.exists_counts l
    obtain ⟨s, hs⟩ := hf.onto hu
    obtain ⟨w, hw⟩ := hg.total (hf.dom hs).1 (hf.dom hs).2.1
    rw [z.counts_eq h.1 l.1 hf hg hs hw]
    exact (hg.dom hw).2.2
  exact z.ext fun u ↦ ⟨sub h l, sub l h⟩

variable (tr : IsTree E T R)
include tr

/-- The isomorphism f which counts the predecessors of t sends a predecessor to its height. -/
theorem height_of_pred (tT : E t T) (oc : IsOrdinal E c) (h : Counts E T R t c f)
    (k : Rel E f x a) : HasHeight E T R x a := by
  -- The restriction g of f to the predecessors of x counts them.
  obtain ⟨xT, xt, ac⟩ := h.dom k
  obtain ⟨g, -, hg⟩ := z.graph ![f] (P := fun q y b ↦ Rel E (q 0) y b)
    (by one_formula [rel _ _ _]) T a
  have up {y} (yT : E y T) (yx : Rel E R y x) : Rel E R y t := tr.transitive y x t yT xT tT yx xt
  refine z.hasHeight_of_counts (f := g) (oc.mem ac) ⟨fun {y b} l ↦ ?_, fun {y} yT yx ↦ ?_,
    fun {b} hb ↦ ?_, fun l m ↦ h.fn ((hg _ _).mp l).2.2 ((hg _ _).mp m).2.2,
    fun l m ↦ h.inj ((hg _ _).mp l).2.2 ((hg _ _).mp m).2.2,
    fun l m ↦ h.iso ((hg _ _).mp l).2.2 ((hg _ _).mp m).2.2⟩
  · obtain ⟨yT, ba, l⟩ := (hg y b).mp l
    exact ⟨yT, (h.iso l k).mpr ba, ba⟩
  · obtain ⟨b, hb⟩ := h.total yT (up yT yx)
    exact ⟨b, (hg y b).mpr ⟨yT, (h.iso hb k).mp yx, hb⟩⟩
  obtain ⟨y, hy⟩ := h.onto (oc.1 a ac b hb)
  exact ⟨y, (hg y b).mpr ⟨(h.dom hy).1, hb, hy⟩⟩

/-- A node has a predecessor at every smaller height. -/
theorem exists_pred_of_height (yT : E y T) (hy : HasHeight E T R y b) (l : E a b) :
    ∃ x, E x T ∧ Rel E R x y ∧ HasHeight E T R x a := by
  obtain ⟨f, hf⟩ := z.exists_counts hy
  obtain ⟨x, hx⟩ := hf.onto l
  exact ⟨x, (hf.dom hx).1, (hf.dom hx).2.1, z.height_of_pred tr yT hy.1 hf hx⟩

/-- Two predecessors x, y of one node are compared in the same way as their heights. -/
theorem compare_preds (sT : E s T) (hs : HasHeight E T R s c) (xT : E x T) (yT : E y T)
    (xs : Rel E R x s) (ys : Rel E R y s) (hx : HasHeight E T R x a) (hy : HasHeight E T R y b) :
    (Rel E R x y ↔ E a b) ∧ (a = b → x = y) := by
  obtain ⟨f, hf⟩ := z.exists_counts hs
  obtain ⟨a', ha⟩ := hf.total xT xs
  obtain ⟨b', hb⟩ := hf.total yT ys
  rw [z.height_unique hx (z.height_of_pred tr sT hs.1 hf ha),
    z.height_unique hy (z.height_of_pred tr sT hs.1 hf hb)]
  exact ⟨hf.iso ha hb, fun e ↦ hf.inj ha (e ▸ hb)⟩

/-! ### Cofinal branches

Suppose that the nodes of a linearly ordered set F have unbounded heights. We close F downwards, and
we obtain a cofinal branch, because every node has a predecessor at every smaller height.
-/

/-- Let F be a linearly ordered set of nodes whose heights are unbounded in k. Then all nodes below
or equal to a member of F form a cofinal branch. -/
theorem exists_cofinalBranch {F : M} (sub : ∀ x, E x F → E x T)
    (lin : ∀ x y, E x F → E y F → Rel E R x y ∨ x = y ∨ Rel E R y x)
    (high : ∀ a, E a k → ∃ t b, E t F ∧ E a b ∧ HasHeight E T R t b) :
    ∃ B, IsCofinalBranch E k T R B := by
  obtain ⟨B, hB⟩ := z.sep ![F, R] (P := fun q s ↦ ∃ t, E t (q 0) ∧ (s = t ∨ Rel E (q 1) s t))
    (by one_formula [rel _ _ _]) T
  refine ⟨B, fun s hs ↦ ((hB s).mp hs).1, fun s s' hs hs' ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨sT, t, tF, m⟩ := (hB s).mp hs
    obtain ⟨sT', t', tF', m'⟩ := (hB s').mp hs'
    -- Both nodes are below or equal to the larger one of t and t'.
    have step {s t t'} (sT : E s T) (tF : E t F) (tF' : E t' F) (m : s = t ∨ Rel E R s t)
        (n : t = t' ∨ Rel E R t t') : s = t' ∨ Rel E R s t' := by
      rcases m with rfl | m
      · exact n
      rcases n with rfl | n
      · exact .inr m
      exact .inr (tr.transitive s t t' sT (sub t tF) (sub t' tF') m n)
    have common {u} (uT : E u T) (n : s = u ∨ Rel E R s u) (n' : s' = u ∨ Rel E R s' u) :
        Rel E R s s' ∨ s = s' ∨ Rel E R s' s := by
      rcases n with rfl | n
      · exact .inr (n'.imp Eq.symm id)
      rcases n' with rfl | n'
      · exact .inl n
      exact tr.linear u s s' uT sT sT' n n'
    rcases lin t t' tF tF' with l | l | l
    · exact common (sub t' tF') (step sT tF tF' m (.inr l)) m'
    · exact common (sub t' tF') (step sT tF tF' m (.inl l)) m'
    exact common (sub t tF) m (step sT' tF' tF m' (.inr l))
  obtain ⟨t, b, tF, ab, h⟩ := high a ha
  obtain ⟨x, xT, m, hx⟩ := z.exists_pred_of_height tr (sub t tF) h ab
  exact ⟨x, (hB x).mpr ⟨xT, t, tF, .inr m⟩, hx⟩

end ZFC

end NoAronszajn
