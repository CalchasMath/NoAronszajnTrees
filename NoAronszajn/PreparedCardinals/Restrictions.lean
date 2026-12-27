module

public import NoAronszajn.Forcing.OperationsOnNames

/-!
# Restricting conditions to small sets of coordinates

In the branch lemma of the next chapter a partial ordering W stands beside the forcing which we
study. It belongs to the ground model, but it is neither closed nor small. The reader should think
of the conditions of a Mitchell-type forcing M(β,τ,θ) which are compared uniformly, that is, of
partial functions with small supports, and of products of such partial orderings. What can help us
if we have to find common extensions of conditions of W? It is the fact that the supports are small.
In this chapter we say what exactly we need, and we show that it is true in the examples.

**The idea.** Let θ be inaccessible, and let κ < θ be regular. Every condition w has a support,
which is a set of fewer than κ coordinates, and for every set S of coordinates there is a
restriction of w to S. The definition `Restrictions` lists the obvious properties of these
restrictions, and three further ones.

First, there are fewer than θ restrictions to a given set of fewer than θ coordinates. So we can use
the pigeonhole principle. Secondly, suppose that the coordinates of w do not matter between S and a
larger set T, that is, that w has the same restriction to S and to T. If w₁ is a condition with
coordinates in T, and if w extends the restriction of w₁ to S, then w and w₁ are compatible.
Thirdly, two compatible conditions have a common extension which contains no more information than
both of them together.

How is this used? Suppose that κ many intervals of coordinates are given, one above the other. Since
the support of w has fewer than κ elements, w misses one of them: its restrictions to the lower end
and to the upper end of the interval are the same (`Restrictions.misses`). Now let w extend some
condition r, and let w₁ be a condition with coordinates up to the upper end whose restriction to the
lower end is r. Then w and w₁ are compatible, by the second property. This is familiar from
Δ-systems, where r is the root.

## Main definitions

* `PreparedCardinal.Restrictions`: supports, and restrictions to sets of coordinates.
* `PreparedCardinal.Restrictions.ofSupports`: partial functions with small supports, where a larger
  function is an extension.
* `PreparedCardinal.Restrictions.ofSmall`: a partial ordering with fewer than θ elements.
* `PreparedCardinal.Restrictions.pi`, `PreparedCardinal.Restrictions.prod`: products.

## Main results

* `PreparedCardinal.Restrictions.bound`: fewer than θ small sets of coordinates have an upper bound.
* `PreparedCardinal.Restrictions.misses`: a condition misses one of κ many intervals.
-/

@[expose] public section

open Cardinal Set TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.PreparedCardinal
open Posets Iterations TauCeti.Forcing.LtPartialFunction

/-- Restrictions for the conditions of a partial ordering W. Each condition w has a support, which
is a set of fewer than κ coordinates, and for every set S of coordinates there is the restriction of
w to S. -/
structure Restrictions (W : Type u) [Preorder W] (θ κ : Cardinal.{u}) where
  /-- The set of coordinates. -/
  I : Type u
  /-- The support of a condition. -/
  supp : W → Set I
  small : ∀ w, #(supp w) < κ
  /-- The restriction of a condition to a set of coordinates. -/
  cut : Set I → W → W
  /-- There are fewer than θ restrictions to a set of fewer than θ coordinates. -/
  few : ∀ {S : Set I}, #S < θ → #(range (cut S)) < θ
  twice : ∀ S T w, cut S (cut T w) = cut (S ∩ T) w
  /-- The restriction depends only on the part of S which belongs to the support. -/
  congr : ∀ {S T w}, (∀ i ∈ supp w, i ∈ S ↔ i ∈ T) → cut S w = cut T w
  full : ∀ w, cut (supp w) w = w
  mono : ∀ {w v}, w ≤ v → ∀ S, cut S w ≤ cut S v
  /-- Let the restrictions of w to S and to T be the same, and let w₁ be its own restriction to T.
  If w extends the restriction of w₁ to S, then w and w₁ have a common extension. -/
  merge : ∀ {w w₁ S T}, cut S w = cut T w → cut T w₁ = w₁ → w ≤ cut S w₁ → ∃ w₂ ≤ w, w₂ ≤ w₁
  /-- If w and w' are compatible, then they have a common extension w₁ which contains no more
  information: if w and w' have the same restriction to S, then so has w₁. -/
  unite : ∀ {v w w'}, v ≤ w → v ≤ w' → ∃ w₁ ≤ w, w₁ ≤ w' ∧ ∀ S, cut S w = cut S w' →
    cut S w₁ = cut S w

namespace Restrictions
variable {W W' K : Type u} [Preorder W] [Preorder W'] {θ κ : Cardinal.{u}}

section
variable (R : Restrictions W θ κ)

/-- The sets of fewer than θ coordinates. -/
abbrev SmallSet := {S : Set R.I // #S < θ}

/-- For a regular θ, fewer than θ small sets of coordinates have a least upper bound. -/
theorem exists_lub (reg : θ.IsRegular) {T : Type u} (few : #T < θ) (β : T → R.SmallSet) :
    ∃ γ : R.SmallSet, (∀ t, β t ≤ γ) ∧ ∀ δ, (∀ t, β t ≤ δ) → γ ≤ δ :=
  ⟨⟨⋃ t, (β t).val, (card_iUnion_lt_iff_forall_of_isRegular reg few).mpr fun t ↦ (β t).property⟩,
    subset_iUnion fun t ↦ (β t).val, fun _ h ↦ iUnion_subset h⟩

/-- They have an upper bound above a given small set. -/
theorem bound (reg : θ.IsRegular) {T : Type u} (few : #T < θ) (β : T → R.SmallSet)
    (β₀ : R.SmallSet) : ∃ γ ≥ β₀, ∀ t, β t ≤ γ := by
  obtain ⟨γ, h, _⟩ := R.exists_lub reg (option_small reg.aleph0_le few) fun t ↦ t.elim β₀ β
  exact ⟨γ, h none, fun t ↦ h (some t)⟩

/-- If S is contained in T, then the restrictions of w to S and to T are related as expected. -/
theorem cut_of_subset {S T : Set R.I} (l : S ⊆ T) (w : W) :
    R.cut S (R.cut T w) = R.cut S w ∧ R.cut T (R.cut S w) = R.cut S w :=
  ⟨by rw [R.twice, inter_eq_left.mpr l], by rw [R.twice, inter_eq_right.mpr l]⟩

/-- If w is its own restriction to S, then also to every larger set. -/
theorem cut_eq_of_subset {S T : Set R.I} (l : S ⊆ T) {w : W} (h : R.cut S w = w) :
    R.cut T w = w := by rw [← h, (R.cut_of_subset l w).2]

/-- If the restrictions of w to S and to T are the same, then also those to all sets between S and
T.
-/
theorem between {S Q T : Set R.I} (l : S ⊆ Q) (l' : Q ⊆ T) {w : W} (h : R.cut S w = R.cut T w) :
    R.cut Q w = R.cut T w := by
  rw [← (R.cut_of_subset l' w).1, ← h, (R.cut_of_subset l w).2]

/-- Let at least κ intervals between sets β(i) ⊆ γ(i) of coordinates be given, one above the other.
Then w misses one of them: its restrictions to β(i) and to γ(i) are the same. -/
theorem misses {J : Type u} [LinearOrder J] (big : κ ≤ #J) (w : W) {β γ : J → Set R.I}
    (ord : ∀ i j, i < j → γ i ⊆ β j) (fit : ∀ i, β i ⊆ γ i) :
    ∃ i, R.cut (β i) w = R.cut (γ i) w := by
  -- Otherwise the support of w contains an element of each interval.
  by_contra! no
  have ex (i : J) : ∃ a ∈ R.supp w, a ∈ γ i ∧ a ∉ β i := by
    by_contra! q
    exact no i (R.congr fun a ha ↦ ⟨fun h ↦ fit i h, fun h ↦ q a ha h⟩)
  choose a ha hh hl using ex
  have ne {i j : J} (l : i < j) : a i ≠ a j := fun e ↦ hl j (ord i j l (e ▸ hh i))
  refine ((big.trans (mk_le_of_injective (f := fun i ↦ (⟨a i, ha i⟩ : R.supp w)) fun i j e ↦ ?_)
    ).trans_lt (R.small w)).false
  have e : a i = a j := congrArg Subtype.val e
  by_contra n
  exact (lt_or_gt_of_ne n).elim (fun l ↦ ne l e) fun l ↦ ne l e.symm

/-- The bound κ for the supports may be replaced by a greater one. -/
def grows {κ' : Cardinal.{u}} (le : κ ≤ κ') : Restrictions W θ κ' :=
  { R with small := fun w ↦ (R.small w).trans_le le }

end

/-! ### Examples -/

/-- The partial functions with fewer than γ entries, where a larger function is an extension. Here θ
is inaccessible, γ is infinite, and there are fewer than θ possible values at each argument. There
may be any number of arguments. -/
def ofSupports {γ : Cardinal.{u}} {I : Type u} {A : I → Type u} (high : θ.IsInaccessible)
    (inf : ℵ₀ ≤ γ) (size : ∀ i, #(A i) < θ) : Restrictions (SmallSupport γ A) θ γ :=
  have ext {x y : SmallSupport γ A} (h : ∀ i b, x.lookup i = some b ↔ y.lookup i = some b) :
      x = y := LtPartialFunction.ext fun i ↦ Option.ext (h i)
  { I := I
    supp := dom
    small := mk_dom_lt
    cut := restrictSupport
    few {S} h := by
      refine (mk_le_of_injective (f := fun (x : range (restrictSupport (κ := γ) (A := A) S))
        (i : S) ↦ x.val.lookup i.val) ?_).trans_lt (mk_pi_lt high h fun i ↦
          option_small high.aleph0_lt.le (size i.val))
      rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
      refine Subtype.ext (ext fun i b ↦ ?_)
      by_cases hi : i ∈ S
      · exact iff_of_eq (congrArg (· = some b) (congrFun h ⟨i, hi⟩))
      rw [lookup_restrict, lookup_restrict]
      exact iff_of_false (fun h ↦ hi h.1) fun h ↦ hi h.1
    twice S T x := ext fun i b ↦ by
      rw [lookup_restrict, lookup_restrict, lookup_restrict]; exact and_assoc.symm
    congr h := ext fun i b ↦ by
      rw [lookup_restrict, lookup_restrict]
      exact and_congr_left fun e ↦ h i (mem_dom_iff_exists.mpr ⟨b, e⟩)
    full x := restrictSupport_eq_self subset_rfl
    mono l S := restrictSupport_mono S l
    -- If x and y have the values b and c at i, then i belongs to S, and so b = c.
    merge {x y S T} h h₁ l := (exists_le_le_iff_agree inf).mpr (agree_iff.mpr fun i b c e e' ↦
      have hi : i ∈ S := (lookup_restrict.mp
        (h ▸ lookup_restrict.mpr ⟨(lookup_restrict.mp (h₁.symm ▸ e')).1, e⟩)).1
      Option.some.inj (e.symm.trans (LtPartialFunction.le_def.mp l (lookup_restrict.mpr ⟨hi, e'⟩))))
    unite {v x y} h k := by
      refine ⟨fill inf x y, fill_le_left, fill_le_right ⟨v, h, k⟩, fun S q ↦ ext fun i b ↦ ?_⟩
      rw [lookup_restrict, lookup_restrict]
      refine and_congr_right fun m ↦ ⟨fun e ↦ (fill_cases e).elim id fun ⟨_, e⟩ ↦ ?_, fill_of_left⟩
      exact (lookup_restrict.mp (q ▸ lookup_restrict.mpr ⟨m, e⟩)).2 }

/-- In a partial ordering with fewer than θ elements nothing has to be restricted. -/
def ofSmall (pos : 0 < κ) (few : #W < θ) : Restrictions W θ κ where
  I := PEmpty.{u+1}
  supp _ := ∅
  small _ := by simpa
  cut _ := id
  few _ := (mk_set_le _).trans_lt few
  twice _ _ _ := rfl
  congr _ := rfl
  full _ := rfl
  mono h _ := h
  merge _ _ h := ⟨_, le_rfl, h⟩
  unite {v w w'} h k := by
    by_cases q : w = w'
    · exact ⟨w, le_rfl, q.le, fun _ _ ↦ rfl⟩
    exact ⟨v, h, k, fun _ a ↦ (q a).elim⟩

/-- The full product of fewer than κ partial orderings, where κ ≤ θ is regular and θ is
inaccessible.
-/
def pi {W : K → Type u} [∀ k, Preorder (W k)] (R : ∀ k, Restrictions (W k) θ κ)
    (high : θ.IsInaccessible) (reg : κ.IsRegular) (le : κ ≤ θ) (few : #K < κ) :
    Restrictions (∀ k, W k) θ κ where
  I := Σ k, (R k).I
  supp w := {p | p.2 ∈ (R p.1).supp (w p.1)}
  small w := (mk_le_of_injective (f := fun p : {p : Σ k, (R k).I | p.2 ∈ (R p.1).supp (w p.1)} ↦
    (⟨p.val.1, p.val.2, p.property⟩ : Σ k, (R k).supp (w k))) fun p q e ↦ by
      obtain ⟨⟨k, i⟩, h⟩ := p; obtain ⟨⟨k', i'⟩, h'⟩ := q; cases e; rfl).trans_lt
    (mk_sigma_lt reg few fun k ↦ (R k).small (w k))
  cut S w k := (R k).cut {i | (⟨k, i⟩ : Σ k, (R k).I) ∈ S} (w k)
  few {S} h := by
    let part (k : K) : Set (R k).I := {i | (⟨k, i⟩ : Σ k, (R k).I) ∈ S}
    refine (mk_le_of_injective (f := fun (w : range fun (w : ∀ k, W k) k ↦
      (R k).cut (part k) (w k)) k ↦ (⟨w.val k, let ⟨v, e⟩ := w.property; ⟨v k, congrFun e k⟩⟩ :
        range ((R k).cut (part k)))) fun v w h ↦ ?_).trans_lt
      (mk_pi_lt high (few.trans_le le) fun k ↦ (R k).few
        ((mk_preimage_of_injective _ _ sigma_mk_injective).trans_lt h))
    exact Subtype.ext (funext fun k ↦ congrArg Subtype.val (congrFun h k))
  twice S T w := funext fun k ↦ (R k).twice _ _ (w k)
  congr h := funext fun k ↦ (R k).congr fun i hi ↦ h ⟨k, i⟩ hi
  full w := funext fun k ↦ (R k).full (w k)
  mono l S k := (R k).mono (l k) _
  merge h h₁ l := by
    choose u a b using fun k ↦ (R k).merge (congrFun h k) (congrFun h₁ k) (l k)
    exact ⟨u, a, b⟩
  unite h k := by
    choose u a b c using fun i ↦ (R i).unite (h i) (k i)
    exact ⟨u, a, b, fun S q ↦ funext fun i ↦ c i _ (congrFun q i)⟩

/-- The product of two partial orderings. -/
def prod (R : Restrictions W θ κ) (R' : Restrictions W' θ κ) (inf : ℵ₀ ≤ κ) (le : κ ≤ θ) :
    Restrictions (W × W') θ κ where
  I := R.I ⊕ R'.I
  supp w := Sum.inl '' R.supp w.1 ∪ Sum.inr '' R'.supp w.2
  small w := (mk_union_le _ _).trans_lt (add_lt_of_lt inf (mk_image_le.trans_lt (R.small _))
    (mk_image_le.trans_lt (R'.small _)))
  cut S w := (R.cut (Sum.inl ⁻¹' S) w.1, R'.cut (Sum.inr ⁻¹' S) w.2)
  few {S} h := (mk_le_mk_of_subset (t := range (R.cut (Sum.inl ⁻¹' S)) ×ˢ
      range (R'.cut (Sum.inr ⁻¹' S))) (range_subset_iff.mpr fun w ↦ ⟨⟨_, rfl⟩, _, rfl⟩)).trans_lt
    ((mk_setProd _ _).trans_lt (mul_lt_of_lt (inf.trans le)
      (R.few ((mk_preimage_of_injective _ _ Sum.inl_injective).trans_lt h))
      (R'.few ((mk_preimage_of_injective _ _ Sum.inr_injective).trans_lt h))))
  twice _ _ _ := Prod.ext (R.twice _ _ _) (R'.twice _ _ _)
  congr h := Prod.ext (R.congr fun i hi ↦ h (.inl i) (.inl ⟨i, hi, rfl⟩))
    (R'.congr fun i hi ↦ h (.inr i) (.inr ⟨i, hi, rfl⟩))
  full w := Prod.ext ((R.congr (by simp)).trans (R.full _)) ((R'.congr (by simp)).trans (R'.full _))
  mono l _ := ⟨R.mono l.1 _, R'.mono l.2 _⟩
  merge h h₁ l :=
    let ⟨u, a, b⟩ := R.merge (congrArg Prod.fst h) (congrArg Prod.fst h₁) l.1
    let ⟨u', a', b'⟩ := R'.merge (congrArg Prod.snd h) (congrArg Prod.snd h₁) l.2
    ⟨(u, u'), ⟨a, a'⟩, b, b'⟩
  unite h k :=
    let ⟨u, a, b, c⟩ := R.unite h.1 k.1
    let ⟨u', a', b', c'⟩ := R'.unite h.2 k.2
    ⟨(u, u'), ⟨a, a'⟩, ⟨b, b'⟩, fun _ q ↦
      Prod.ext (c _ (congrArg Prod.fst q)) (c' _ (congrArg Prod.snd q))⟩

end Restrictions

end TreeProperty.PreparedCardinal
