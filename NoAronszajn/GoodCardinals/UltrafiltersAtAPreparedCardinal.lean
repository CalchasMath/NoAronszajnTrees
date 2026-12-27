module

public import NoAronszajn.GoodCardinals.HarmlessForcings
public import NoAronszajn.PreparedCardinals.LiftingThroughAPreparation
public import NoAronszajn.SingularSuccessors.GenericUltrafilters

/-!
# Generic ultrafilters at a prepared cardinal

In order to show that μ is a good singular cardinal in the extension by a forcing F, we need generic
ultrafilters at many cardinals a below μ. They are described by `Posets.UltrafilterData` in
SingularSuccessors/GenericUltrafilters. In this chapter we obtain them from the preparation of a
single cardinal ξ ≤ μ, in the sense of PreparedCardinals/PreparationOfACardinal.

Let P be a partial ordering with few elements, and let L̇ be the P-name for the preparation of ξ. We
suppose that F has the form P ∗ L̇ ∗ Ẋ ∗ Ṡ, up to a dense embedding. Here Ẋ is forced to be
<ξ-directed closed, and Ṡ is a P-name which is harmless at ξ, as in
GoodCardinals/HarmlessForcings.

**The idea.** Let j be an embedding with critical point ξ, given by a measure in V. The lottery in
L̇ absorbs Ẋ. So j lifts to the extension by P ∗ L̇ ∗ Ẋ
(`PartialMemory.Preparation.exists_lifting`), and the lifting exists after forcing with a tail,
which is forced to be <ξ-directed closed, and with new Cohen conditions. And j lifts to the
extension by Ṡ, because Ṡ is harmless. Here the lifting exists after forcing with a product Q × Y,
where Q is <t-closed and Y is a-Knaster. All that the two forcings have in common is P, and P is not
moved by j. So the two liftings fit together, and j lifts to V^F. This gives us an ultrafilter on
the set of all small subsets of a given set E, in the usual way: a set A belongs to it if and only
if j''E ∈ j(A). To put it differently, for almost every z it is forced that the trace of z on E
belongs to A.

What else do we have to know? The ultrafilter is added by the product of the tail, the new Cohen
conditions, Q and Y. The first three of them form a <t-closed partial ordering in V, if we use the
term ordering for the tail. But the argument of Magidor and Shelah needs a second ordering of these
conditions, which is an F-name. In this ordering, descending sequences of length cof μ in V^F have
to have lower bounds, although F is far from being closed. Moreover, what a condition forces about
the ultrafilter has to be forced by all conditions which are stronger in the second ordering. This
is where the notion of a tame name is used. The tail is compared as it is forced by the generic
filter, two Cohen conditions are compared by what is forced about their values, and the second
ordering of Q belongs to the definition of a harmless forcing. Lower bounds then exist by
`Posets.exists_bound_of_names`, since the sequences of length cof μ in V^F already belong to the
extension by a small factor of P.

## Main results

* `Iterations.EmbeddingLifts.exists_ultrafilterData`: if the embedding lifts to V^C, after forcing
  with a tame partial ordering, then there is a generic ultrafilter for the extension by C and by a
  harmless forcing.
* `PartialMemory.Preparation.exists_ultrafilterData`: there is a generic ultrafilter for the
  extension by P ∗ L̇ ∗ Ẋ ∗ Ṡ, where L̇ is the preparation of ξ.
-/

@[expose] public section

open Cardinal Set Order
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets Iterations

/-! ### From a lifting to a generic ultrafilter

Let C be a partial ordering, and let Ġ and Ṡ be C-names. We suppose that the embedding which is
given by the measure U lifts to V^C, where the lifting exists in the extension by C ∗ Ġ, and that Ṡ
is harmless. For the forcing C ∗ Ṡ we take the two liftings together. Let c = (c₀,x) be a condition
of C ∗ Ṡ, and let p = ((g,q),y), where g is a condition of Ġ, and where q and y belong to the
partial orderings Q and Y which add the lifting for Ṡ. We say that a condition (r,m) lies below the
image of c and p at the point z if r lies below the image of c₀ and g, and m lies below the image of
x, q and y. Then (c,p) forces that A belongs to the ultrafilter if for almost every z, every such
condition forces that the trace tr z belongs to A.

In the applications the forcing which interests us is not literally C ∗ Ṡ. But there is a map f from
this forcing F to C ∗ Ṡ which preserves and reflects the ordering, and whose image is dense. We say
that f is a *dense embedding* of F into C ∗ Ṡ, and we state the theorem for such a partial ordering
F.
-/

section
variable {ξ μ t a : Cardinal.{u}} {Z E Λ G₀ C F P₁ : Type u} [Preorder C] [Preorder F]
    [Preorder P₁] [Preorder G₀] [Nonempty G₀] {U : Measure ξ Z} {G : PosetName C G₀}
    {ζ : Posets.Projection C P₁} {S : PosetName C Λ}

/-- Suppose that the embedding given by U lifts to V^C, where the lifting exists after forcing with
a tame partial ordering G, and let S be harmless at ξ. Suppose that U is normal and fine for the
ordinals below ξ and for the elements of E, where the trace tr z of every point z on E has size at
most μ. Let f be a dense embedding of F into C ∗ S. Let a and t be cardinals such that cof μ < a
< t ≤ ξ ≤ μ, and suppose that all sequences of length cof μ in the extension by F belong to the
extension by a factor P₁ of C with fewer than a elements. Then we have the data at a for the
argument of Magidor and Shelah, for the forcing F and the set E. -/
theorem Iterations.EmbeddingLifts.exists_ultrafilterData (T₁ : EmbeddingLifts U G.fst)
    (tame : IsTame t a ζ G) (beside : IsHarmless t a ξ ζ S) (f : Posets.Projection F S.TwoStep)
    (on : f.HasDenseImage) (refl : ∀ {x y}, f x ≤ f y → x ≤ y) {pt : Z → Idx ξ}
    (points : IsNormalFineFor U fun z ↦ Iio (pt z)) {tr : Z → Set E} (traces : IsNormalFineFor U tr)
    (size : ∀ z, #(tr z) ≤ μ) (inf : ℵ₀ ≤ a) (ta : a < t) (tx : t ≤ ξ) (xm : ξ ≤ μ)
    (cofa : μ.ord.cof < a) (few : #P₁ < a) {η : Posets.Projection F P₁}
    (fac : ∀ x, η x = ζ (f x).1) (reads : AddsNoSequences η (succ μ.ord.cof)) :
    Nonempty (UltrafilterData μ a t F E) := by
  obtain ⟨_, pres, lifts⟩ := beside
  obtain ⟨Q, Y, _, _, _, _, R, T₂, tame₂, thin, fit⟩ := lifts U pt points
  -- The names G and R give the second ordering of the closed part G₀ × Q.
  let N : PosetName S.TwoStep (G₀ × Q) := (G.prodName R).pull S.fst
  have tN : IsTame t a (S.fst.comp ζ) N := (tame.both tame₂).pull S.fst
  let ix (z : Z) : SmallSet μ E := ⟨tr z, size z⟩
  -- The condition e lies below the image of c and p at the point z.
  let On (c : S.TwoStep) (p : (G₀ × Q) × Y) (z : Z) (e : S.TwoStep) : Prop :=
    ∃ r m, T₁.mark (c.1, p.1.1) z r ∧ T₂.mark (c.2, p.1.2, p.2) z m ∧
      e ≤ (show S.TwoStep from (r, m))
  have old {c p z e} (h : On c p z e) : e ≤ c := by
    obtain ⟨r, m, h₁, h₂, l⟩ := h
    exact l.trans ⟨T₁.old h₁, pres.ext (T₂.old h₂) _⟩
  have low {c p z e e'} (l : e' ≤ e) (h : On c p z e) : On c p z e' := by
    obtain ⟨r, m, h₁, h₂, k⟩ := h
    exact ⟨r, m, h₁, h₂, l.trans k⟩
  have pos (c p) : ∀ᶠ z in U, ∃ e, On c p z (f e) := by
    filter_upwards [T₁.possible (c.1, p.1.1), T₂.possible (c.2, p.1.2, p.2)] with z ⟨r, a⟩ ⟨m, b⟩
    obtain ⟨e, he⟩ := on (show S.TwoStep from (r, m))
    exact ⟨e, r, m, a, b, he⟩
  -- What lies below the image of an extension of c and p lies below the image of c and p. Here it
  -- is sufficient that the closed part of p is extended in the second ordering.
  have mono {c c' p p'} (l : c' ≤ c) (h : N.le c' p'.1 p.1) (k : p'.2 ≤ p.2) :
      ∀ᶠ z in U, ∀ e, On c' p' z e → On c p z e := by
    filter_upwards [T₁.mono (k := (c.1, p.1.1)) (k' := (c'.1, p'.1.1)) ⟨l.1, h.1⟩,
      T₂.mono (show (c'.2, p'.1.2, p'.2) ≤ (c'.2, p'.1.2, p.2) from ⟨le_rfl, le_rfl, k⟩),
      T₂.possible (c.2, p.1.2, p.2)] with z h₁ h₂ h₃ e ⟨r, m, a, b, i⟩
    obtain ⟨s, b', i'⟩ := fit l.2 h.2 h₃ (h₂ m b)
    exact ⟨r, s, h₁ r a, b', i.trans ⟨le_rfl, S.mono (T₁.old a) i'⟩⟩
  -- Genericity. If g z lies below the image of c and p for almost every z, then c and p can be
  -- extended so that their image lies below g z.
  have hit (c p) (g : Z → S.TwoStep) (h : ∀ᶠ z in U, On c p z (g z)) :
      ∃ c' ≤ c, ∃ p' ≤ p, ∀ᶠ z in U, ∀ e, On c' p' z e → e ≤ g z := by
    have each (z) : ∃ w, On c p z (g z) → T₁.mark (c.1, p.1.1) z (g z).1 ∧
        T₂.mark (c.2, p.1.2, p.2) z w ∧ S.le (g z).1 w (g z).2 := by
      by_cases g : On c p z (g z)
      · obtain ⟨r, m, a, b, l⟩ := g
        obtain ⟨w, k, e⟩ := pres.lift l.2
        exact ⟨w, fun _ ↦ ⟨T₁.lower l.1 a, T₂.lower k b, e⟩⟩
      exact ⟨c.2, fun h ↦ (g h).elim⟩
    choose w hw using each
    obtain ⟨k₁, l₁, s₁⟩ := T₁.split (c.1, p.1.1) (fun z ↦ (g z).1) (h.mono fun z o ↦ (hw z o).1)
    obtain ⟨⟨x, q⟩, l₂, s₂⟩ := T₂.split (c.2, p.1.2, p.2) w (h.mono fun z o ↦ (hw z o).2.1)
    -- The coordinate of k₁ in G₀ extends the one of p only in the second ordering. So we replace it
    -- by a condition g which extends the one of p in both orderings.
    obtain ⟨g, lg, e⟩ := tame.lift l₁.2
    refine ⟨(k₁.1, x), ⟨l₁.1, pres.ext l₂.1 _⟩, ((g, q.1), q.2), ⟨⟨lg, l₂.2.1⟩, l₂.2.2⟩, ?_⟩
    filter_upwards [s₁, s₂, T₁.mono (k := k₁) (k' := (k₁.1, g)) ⟨le_rfl, e⟩, h] with
      z s₁ s₂ s₃ o i ⟨r, y, a, b, l⟩
    have lr := s₁ r (s₃ r a)
    exact l.trans ⟨lr, S.trans (pres.ext (s₂ y b) _) (S.mono lr (hw z o).2.2)⟩
  have ca : succ μ.ord.cof ≤ a := succ_le_of_lt cofa
  exact ⟨{
    Q := G₀ × Q
    X := Y
    gap := ta
    upper := tx.trans xm
    cl := tN.closed
    thin := thin
    test := {
      yes := fun c p A ↦ ∀ᶠ z in U, ∀ e, On (f c) p z (f e) → A (ix z) e
      mono := fun l k inc h ↦ by
        filter_upwards [h, mono (f.mono l) (tN.ext k.1 _) k.2] with z g g' e o
        exact inc _ e (refl (old o)) (g e (g' _ o))
      meet := fun {c p _ _} a b ↦ by
        obtain ⟨z, ⟨a, b⟩, e, o⟩ := ((a.and b).and (pos (f c) p)).exists
        exact ⟨ix z, e, refl (old o), a e o, b e o⟩
      -- If fewer than ξ sets cover all sets which contain x, then one of them is chosen for almost
      -- every z, and by genericity this can be forced.
      select := fun x I small A pers c cov p ↦ by
        obtain ⟨i, h⟩ := U.select (A := fun i z ↦ ∃ e, On (f c) p z (f e) ∧ A i (ix z) e)
          (small.trans_le (ta.le.trans tx)) (by
            filter_upwards [traces.fine x, pos (f c) p] with z m ⟨e, o⟩
            obtain ⟨v, l, i, h⟩ := cov (ix z) m e (refl (old o))
            exact ⟨i, v, low (f.mono l) o, h⟩)
        obtain ⟨g, hg⟩ := h.choice
        obtain ⟨c', lc, p', lp, k⟩ := hit (f c) p (fun z ↦ f (g z)) (hg.mono fun _ e ↦ e.1)
        obtain ⟨v, hv⟩ := on c'
        exact ⟨v, refl (hv.trans lc), p', lp, i, by
          filter_upwards [hg, k, mono hv (N.refl _ p'.1) le_rfl] with z a b m e o using
            pers i _ (refl (b _ (m _ o))) a.2⟩ }
    names := {
      R := N.pull f
      ext := fun l ↦ tN.ext l _
      patch := tN.lift
      closed := fun I _ _ sm g c dec ↦ exists_bound_of_names N f η (S.fst.comp ζ) fac
        reads inf tN.bounds few sm (sm.trans_le ca) g c dec }
    soft := fun {c q r x _} (l : N.le (f c) r q) h ↦
      (h.and (mono (le_refl (f c)) l (le_refl x))).mono fun z g e o ↦ g.1 e (g.2 _ o) }⟩

end

/-! ### The preparation of a cardinal

Let L̇ be the preparation of ξ over a partial ordering P, and let Ẋ be a name for a partial ordering
which is defined over P ∗ L̇ and forced to be <ξ-directed closed. By `Preparation.exists_lifting`
the embedding lifts to the extension by P ∗ L̇ ∗ Ẋ, where the lifting exists after forcing with a
tail and with new Cohen conditions, which are compared as forced by P. This is a tame name, and so
the theorem of the last section applies.
-/

namespace PartialMemory.Preparation
open CohenByNames
variable (N : Preparation.{u}) (P : Type u) [Preorder P] [OrderTop P] (few : #P < N.a)
include few

/-- Let L = N.name P be the preparation of the cardinal ξ over P, and suppose that the function
which belongs to N anticipates all sets of size less than χ, where χ is a strong limit cardinal. Let
X be a name over P ∗ L for a partial ordering which is forced to be <ξ-directed closed, and let S be
a P-name which is harmless at ξ. Let f be a dense embedding of F into P ∗ L ∗ X ∗ S. Let a be
inaccessible, where a < t ≤ N.b, ξ ≤ μ and cof μ < a, and suppose that all sequences of length
cof μ in the extension by F belong to the extension by a factor P₁ of P with fewer than a elements.
Then we have the data at a for the argument of Magidor and Shelah, for the forcing F and every set E
of size less than χ. -/
theorem exists_ultrafilterData {χ μ a t : Cardinal.{u}} {D Λ E F P₁ : Type u} [Preorder P₁]
    [Preorder F] (lim : χ.IsStrongLimit) (super : N.f.AnticipatesBelow χ)
    {X : PosetName (N.name P).TwoStep D} (bd : X.IsDirectedClosed N.ξ) (sD : #D < χ) (sE : #E < χ)
    {S : PosetName P Λ} {ζ : Posets.Projection P P₁} (beside : IsHarmless t a N.ξ ζ S)
    (f : Posets.Projection F (S.pull (X.fst.comp (N.name P).fst)).TwoStep)
    (on : f.HasDenseImage) (refl : ∀ {x y}, f x ≤ f y → x ≤ y)
    (big : a.IsInaccessible) (ta : a < t) (tb : t ≤ N.b) (xm : N.ξ ≤ μ)
    (cofa : μ.ord.cof < a) (few₁ : #P₁ < a) {η : Posets.Projection F P₁}
    (fac : ∀ x, η x = ζ (f x).1.1.1) (reads : AddsNoSequences η (succ μ.ord.cof)) :
    Nonempty (UltrafilterData μ a t F E) := by
  have inf := N.high.aleph0_lt.le
  have tx : t ≤ N.ξ := tb.trans N.b_lt.le
  obtain ⟨Z, U, pt, tr, ⟨points, traces, size⟩, J, Lab, L, ⟨nil⟩, bL, ⟨T₀⟩⟩ :=
    N.exists_lifting few lim super X bd sD sE
  -- The tail and the new Cohen conditions, with the ordering which they have in the ground model.
  let toP : Posets.Projection X.TwoStep P := X.fst.comp (N.name P).fst
  let G := L.wrapped.prodName (cohenPoset N.b toP J)
  have _ : Nonempty (L.TermForcing × CohenCondition N.b P J) := ⟨⟨nil⟩, .empty N.b N.reg.pos _⟩
  have tame : IsTame t a (toP.comp ζ) G :=
    (IsTame.of_directedClosed bL inf tx (ta.le.trans tx) _).both
      (IsTame.cohen N.reg tb (ta.le.trans tb) toP ζ _)
  let T₁ : EmbeddingLifts U G.fst := T₀.congr
    { toFun k := (k.1, (k.2.1.val, k.2.2))
      invFun k := (k.1, (⟨k.2.1⟩, k.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := .rfl } (.refl _) fun _ ↦ rfl
  exact T₁.exists_ultrafilterData tame (beside.pull toP) f on refl points traces
    (fun z ↦ ((size z).trans (N.f.lt _).le).trans xm)
    big.aleph0_lt.le ta tx xm cofa few₁ fac reads

end PartialMemory.Preparation

end TreeProperty
