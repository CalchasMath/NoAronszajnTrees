module

public import NoAronszajn.MitchellForcing.CohenForcing

/-!
# Binary sequences of names

In the usual branch lemma for a Mitchell-type forcing a binary tree of conditions is constructed.
Its height is the width β of the Cohen part. The Cohen part adds ξ many subsets of β, and each of
them describes a path through the tree: at every node its next element of {0,1}, or its next *bit*,
as we shall say, decides whether the path goes to the left or to the right. We want to use this idea
in PreparedCardinals/BranchLemma. But there is a complication. The values of our Cohen conditions
are names, as in MitchellForcing/CohenForcing. So the initial segments of the paths do not belong to
the ground model. In this chapter we explain how to deal with such paths.

**The idea.** A condition does not decide an initial segment of a path, but it can decide a sequence
of names for its bits. So we index the nodes of the tree by sequences of names. An *address*
consists of a place a < β and of a sequence of names for the bits before a. This has a consequence.
Some condition may force that two different addresses are equal, and then it must not matter which
of them we take. We help ourselves with a well-ordering of all sequences of names. Among all
sequences which can still be forced to be equal to a given one we use the first one, and we say that
it *leads* the given one. Different conditions may have different opinions about this, and so there
is only a name for the leading sequence. It follows that a path passes through exactly one address
at every place, and which one it is depends on the generic filter. If something is attached to the
addresses, for instance elements of a partial ordering which is forced to be directed closed, then
the path requests what is attached to the addresses through which it passes. This is why we define
directed closure for requests which depend on the generic filter; see Forcing/TwoStepIterations.

In the second half of the chapter we show that there are enough paths. If C projects to a Cohen part
with ξ coordinates and conditions of size less than β, where β < ξ is regular, then there are
C-names for ξ many paths of length β, any two of which are different. More precisely, every
condition can be extended to one which knows the first place where two given paths part.

## Main definitions

* `BranchLemmas.BinaryTree.Address`: a place, with a sequence of names for the bits before it.
* `BranchLemmas.BinaryTree.Leads`: a sequence of names leads another one.
* `BranchLemmas.BinaryTree.Listing`, `BranchLemmas.BinaryTree.Listing.Passes`: a name for a path;
  the path passes through an address, and has a given bit there.
* `BranchLemmas.BinaryTree.BinarySequences`: names for ξ many paths, any two of which are different.

## Main results

* `BranchLemmas.BinaryTree.Listing.Passes.unique`: a path passes through at most one address at
  every place.
* `BranchLemmas.BinaryTree.Listing.Passes.through`: if a path passes through s and, later, through
  t, then t passes through s.
* `CohenByNames.exists_binarySequences`: the paths which are given by a Cohen part.
* `CohenByNames.card_address_lt`: the number of addresses.
-/

@[expose] public section

open Cardinal Set TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets

/-! ### Sequences of names

Let N be a set of codes, where the code n belongs to a C-name for a bit, called `val n`. We consider
sequences of such codes. Two different sequences s and t may be forced to be equal by a condition c,
that is, all their bits may be forced to be equal. We fix a well-ordering of all sequences. Below
every condition there is one which has settled which is the first sequence that can still be forced
to be equal to s. This is the sequence which leads s.
-/

namespace BranchLemmas.BinaryTree
open Pigeonhole
variable {ξ : Cardinal.{u}} {I C N K : Type u} [Preorder C] (val : N → ElementName C Bit.{u})

/-- The condition c forces that the bits with the codes m and n are equal. -/
def BitsAgree (c : C) (m n : N) := ∀ r ≤ c, ∀ x y, (val m).read r x → (val n).read r y → x = y

variable {val}

/-- Every bit is equal to itself. -/
theorem BitsAgree.refl (c : C) (m : N) : BitsAgree val c m m := fun _ _ _ _ h k ↦ (val m).unique h k

/-- This relation is symmetric. -/
theorem BitsAgree.symm {c m n} (h : BitsAgree val c m n) : BitsAgree val c n m :=
  fun r l x y a b ↦ (h r l y x b a).symm

/-- It is preserved by extensions of the condition. -/
theorem BitsAgree.mono {c r m n} (h : BitsAgree val c m n) (l : r ≤ c) : BitsAgree val r m n :=
  fun s k ↦ h s (k.trans l)

/-- It is transitive. -/
theorem BitsAgree.trans {c x y z} (h : BitsAgree val c x y) (k : BitsAgree val c y z) :
    BitsAgree val c x z := by
  intro r l u w a b
  obtain ⟨s, sl, v, e⟩ := (val y).dense r
  exact (h s (sl.trans l) u v ((val x).mono sl a) e).trans
    (k s (sl.trans l) v w e ((val z).mono sl b))

variable (val)

/-- The condition c forces that the sequences s and t are equal, that is, equal at every place. -/
def SequencesAgree (c : C) (s t : K → N) := ∀ i, BitsAgree val c (s i) (t i)

/-- Say that u leads s at c if and only if c forces u and s to be equal, and no extension of c
forces s to be equal to a sequence which comes before u in the fixed well-ordering. -/
def Leads (c : C) (s u : K → N) :=
  SequencesAgree val c s u ∧ ∀ r ≤ c, ∀ t, SequencesAgree val r s t →
  ¬WellOrderingRel t u

variable {val}

/-- What leads s at c leads s at all extensions of c. -/
theorem Leads.mono {c r : C} {s u : K → N} (h : Leads val c s u) (l : r ≤ c) : Leads val r s u :=
  ⟨fun i ↦ (h.1 i).mono l, fun q k ↦ h.2 q (k.trans l)⟩

/-- At a given condition at most one sequence leads s. -/
theorem Leads.unique {c : C} {s u v : K → N} (h : Leads val c s u) (k : Leads val c s v) :
    u = v := by
  let _ : LinearOrder (K → N) := linearOrderOfSTO WellOrderingRel
  rcases lt_trichotomy u v with l|r|l
  · exact (k.2 c le_rfl u h.1 l).elim
  · exact r
  exact (h.2 c le_rfl v k.1 l).elim

/-- Below every condition there is one at which some sequence leads s. -/
theorem Leads.dense (c : C) (s : K → N) : ∃ r ≤ c, ∃ u, Leads val r s u := by
  let S := {u : K → N | ∃ r ≤ c, SequencesAgree val r s u}
  have ex : S.Nonempty := ⟨s, c, le_rfl, fun i ↦ .refl _ _⟩
  let W : WellFounded (WellOrderingRel (α := K → N)) := WellOrderingRel.isWellOrder.wf
  obtain ⟨r, l, e⟩ := (W.min_mem S ex : ∃ r ≤ c, SequencesAgree val r s (W.min S ex))
  exact ⟨r, l, _, e, fun q k t h ↦ W.not_lt_min S (show t ∈ S from ⟨q, k.trans l, h⟩)⟩

/-- If c forces s and t to be equal, then the same sequence leads both of them. -/
theorem Leads.congr {c : C} {s t u : K → N} (e : SequencesAgree val c s t) (h : Leads val c s u) :
    Leads val c t u :=
  ⟨fun i ↦ (e i).symm.trans (h.1 i), fun r l v k ↦ h.2 r l v fun i ↦ ((e i).mono l).trans (k i)⟩

variable [LinearOrder I]

/-! ### Addresses -/

/-- An address: a place a together with a sequence of codes for the bits before a. -/
abbrev Address (I N : Type u) [LinearOrder I] := Σ a : I, (Iio a → N)

/-- The addresses can be well-ordered in such a way that an address with a smaller place comes
before all addresses with a larger one. -/
theorem ordered (I N : Type u) [LinearOrder I] [WellFoundedLT I] :
    ∃ (_ : LinearOrder (Address I N)), WellFoundedLT (Address I N) ∧
      ∀ v w : Address I N, v.1 < w.1 → v < w := by
  let _ : LinearOrder (Address I N) := linearOrderOfSTO WellOrderingRel
  have wf : WellFoundedLT (Address I N) := ⟨WellOrderingRel.isWellOrder.wf.apply⟩
  let g (v : Address I N) : I ×ₗ Address I N := toLex (v.1, v)
  have inj : Function.Injective g := fun v w h ↦ congrArg (fun x : I ×ₗ Address I N ↦ (ofLex x).2) h
  refine ⟨LinearOrder.lift' g inj, ⟨(InvImage.wf g wellFounded_lt).apply⟩, fun v w h ↦ ?_⟩
  exact (Prod.Lex.toLex_lt_toLex.mpr (.inl h) : g v < g w)

/-! ### Paths

A path is given by a name for a sequence of codes. The codes are not unique; what is determined are
only the bits.
-/

section
variable {U I A : Type u} [Preorder U] [LinearOrder I] (val : A → ElementName U Bit.{u})

/-- A name for a path: `read a f u` says that at u the codes f t, for t ≤ a, are codes for the bits
of the path up to the place a. -/
structure Listing where
  read : I → (I → A) → U → Prop
  mono : ∀ {a f u v}, v ≤ u → read a f u → read a f v
  agree : ∀ {a b f g u}, a ≤ b → read a f u → read b g u → ∀ t ≤ a, BitsAgree val u (f t) (g t)

variable {val}

/-- An address may be regarded as a path which ends at its place. -/
def Listing.ofAddress (s : Address I A) : Listing (I := I) val where
  read a f _ := ∃ l : a < s.1, ∀ t (h : t ≤ a), f t = s.2 ⟨t, h.trans_lt l⟩
  mono _ h := h
  agree := fun l ⟨_, h⟩ ⟨_, k⟩ t ht ↦ by rw [h t ht, k t (ht.trans l)]; exact .refl _ _

/-- At u the path passes through the address s and has the bit d there. -/
def Listing.Passes (ℓ : Listing (I := I) val) (s : Address I A) (d : Bit.{u}) (u : U) : Prop :=
  ∃ f, ℓ.read s.1 f u ∧ Leads val u (fun t : Iio s.1 ↦ f t) s.2 ∧ (val (f s.1)).read u d

namespace Listing.Passes
variable {ℓ : Listing (I := I) val} {s t : Address I A} {d e : Bit.{u}} {u v : U}

/-- This is preserved by extensions of u. -/
theorem mono (h : ℓ.Passes s d u) (l : v ≤ u) : ℓ.Passes s d v :=
  h.imp fun _ h ↦ ⟨ℓ.mono l h.1, h.2.1.mono l, (val _).mono l h.2.2⟩

/-- If at u a path passes through s and, later, through t, then at some extension of u the address t
passes through s with the same bit. -/
theorem through (h : ℓ.Passes s d u) (k : ℓ.Passes t e u) (l : s.1 < t.1) :
    ∃ v ≤ u, (ofAddress t : Listing val).Passes s d v := by
  obtain ⟨f, hf, L, b⟩ := h
  obtain ⟨g, hg, M, _⟩ := k
  have same (r : I) (hr : r ≤ s.1) : BitsAgree val u (f r) (t.2 ⟨r, hr.trans_lt l⟩) :=
    (ℓ.agree l.le hf hg r hr).trans (M.1 ⟨r, hr.trans_lt l⟩)
  obtain ⟨v, vu, e', he⟩ := (val (t.2 ⟨s.1, l⟩)).dense u
  obtain rfl := same s.1 le_rfl v vu _ _ ((val _).mono vu b) he
  let g' (r : I) : A := if hr : r < t.1 then t.2 ⟨r, hr⟩ else f r
  have gg (r) (hr : r < t.1) : g' r = t.2 ⟨r, hr⟩ := dite_eq_left hr
  refine ⟨v, vu, g', ⟨l, fun r hr ↦ gg r _⟩, (L.mono vu).congr fun r ↦ ?_, ?_⟩
  · rw [gg r (r.property.trans l)]
    exact (same r r.property.le).mono vu
  rwa [gg s.1 l]

/-- At every place a path passes through at most one address, and it has at most one bit there. -/
theorem unique (h : ℓ.Passes s d u) (k : ℓ.Passes t e u) (l : s.1 = t.1) : s = t ∧ d = e := by
  obtain ⟨a, s⟩ := s
  obtain ⟨_, t⟩ := t
  obtain rfl : a = _ := l
  obtain ⟨f, hf, L, b⟩ := h
  obtain ⟨g, hg, M, c⟩ := k
  exact ⟨congrArg (Sigma.mk a) ((L.congr fun r : Iio a ↦
    ℓ.agree le_rfl hf hg r.val (le_of_lt r.property)).unique M),
    ℓ.agree le_rfl hf hg a le_rfl u le_rfl _ _ b c⟩

end Listing.Passes

end

/-! ### Many paths -/

/-- C-names for ξ many binary sequences with places in I, any two of which are forced to be
different. -/
structure BinarySequences (val : N → ElementName C Bit.{u}) (I : Type u) [LinearOrder I]
    (ξ : Cardinal.{u}) where
  /-- The i-th sequence, as a path. -/
  listing : Idx ξ → Listing (I := I) val
  /-- Below every condition there is one which decides codes for the bits up to a. -/
  dense : ∀ i a c, ∃ d ≤ c, ∃ f, (listing i).read a f d
  /-- Below every condition there is one which decides the first place a at which the i-th and the
  j-th sequence are different, and their bits at this place. -/
  split : ∀ i j, i ≠ j → ∀ c, ∃ d ≤ c, ∃ a f g, (listing i).read a f d ∧ (listing j).read a g d ∧
    (∀ t < a, BitsAgree val d (f t) (g t)) ∧ ∃ x y, x ≠ y ∧ (val (f a)).read d x ∧
      (val (g a)).read d y

end BranchLemmas.BinaryTree

/-! ### The paths come from the Cohen part

Let C be a partial ordering which projects to a Cohen part with ξ many coordinates. Its generic
function assigns to every coordinate a bit, which is given by a name over L. By an injection of ξ ×
β into ξ we read this function as ξ many sequences of length β. A condition has fewer than β
entries. So every condition can be extended to one with entries for all bits of a sequence up to a
given place, and it can be extended to one which makes two sequences different.
-/

namespace CohenByNames
open Pigeonhole BranchLemmas TauCeti.Forcing.LtPartialFunction
variable {β ξ : Cardinal.{u}} {P L I C : Type u} [Preorder P] [Preorder L] [Preorder C]
    {π : Projection P L}

/-- Let β be an infinite cardinal. For every a < β there are fewer than β ordinals b ≤ a. -/
theorem mk_Iic_lt (inf : ℵ₀ ≤ β) (a : Idx β) : #(Iic a) < β := by
  have eq : Iic a = insert a (Iio a) := by ext i; simp [le_iff_eq_or_lt]
  rw [eq]
  exact mk_insert_le.trans_lt
    (add_lt_of_lt inf (mk_predecessors_lt β a) (one_lt_aleph0.trans_le inf))

/-- A name for a bit over L, regarded as a C-name, where C projects to L. -/
def along (σ : Projection C L) (n : BitName L) : ElementName C Bit.{u} where
  read c x := n.read (σ c) x
  mono l := n.mono (σ.mono l)
  unique := n.unique
  dense c := by
    obtain ⟨r, l, x, h⟩ := n.dense (σ c)
    obtain ⟨d, k, m⟩ := σ.lift c r l
    exact ⟨d, k, x, n.mono m h⟩

/-- If two names for a bit are equal in the sense of the Cohen part, then the bits agree. -/
theorem along_same {σ : Projection C L} {c : C} {m n : BitName L} (h : (bitPoset L).le (σ c) m n) :
    BinaryTree.BitsAgree (along σ) c m n := fun r l x y a b ↦ h (σ r) (σ.mono l) x y a b

/-- Let β be infinite, and let S be a set of fewer than β coordinates. Every condition r of P and
the Cohen part can be extended to one which has entries at all coordinates in S, and at those
coordinates in S where r has no entry the new entries can be prescribed. -/
theorem enter (inf : ℵ₀ ≤ β) (r : CohenTwoStep β π I) (S : Set I) (few : #S < β)
    (d : I → BitName L) :
    ∃ q ≤ r, ∀ i ∈ S, ∃ m, q.2.lookup i = some m ∧ (i ∉ r.2.dom → m = d i) := by
  let R (i : I) (n : BitName L) := i ∈ S ∧ n = (r.2.lookup i).getD (d i)
  obtain ⟨x, l, h⟩ := NewCohenConditions.assign inf r.2 S few R (fun _ _ h ↦ h.1)
      (fun _ _ _ h k ↦ h.2.trans k.2.symm) (by
      rintro i b c e ⟨_, rfl⟩
      rw [show r.2.lookup i = some b from e]; rfl)
  refine ⟨(r.1, x), literal (y := r.2) le_rfl l, fun i s ↦ ⟨_, h i _ ⟨s, rfl⟩, fun n ↦ ?_⟩⟩
  rw [show r.2.lookup i = none from lookup_eq_none_iff.mpr n]; rfl

variable (θ : Projection C (CohenTwoStep β π (Idx ξ)))

/-- The projection from C to L. -/
abbrev toP : Projection C L := (θ.comp (cohenPoset β π (Idx ξ)).fst).comp π

/-- Let β < ξ, where β is regular, and let C project to the Cohen part with ξ coordinates and with
conditions of size less than β. Then there are C-names for ξ many binary sequences of length β, any
two of which are different, in the sense of `BinaryTree.BinarySequences`. The codes of the bits are
the names for bits over L. -/
theorem exists_binarySequences (reg : β.IsRegular) (lt : β < ξ) :
    Nonempty (BinaryTree.BinarySequences (along (toP θ)) (Idx β) ξ) := by
  have inf := reg.aleph0_le.trans lt.le
  have big := reg.aleph0_le
  obtain ⟨g⟩ := (Cardinal.le_def (Idx ξ × Idx β) (Idx ξ)).mp ((prod_bound inf (mk_ord_toType _).le
    ((mk_ord_toType _).le.trans lt.le)).trans (mk_ord_toType _).ge)
  -- The bit of the i-th sequence at the place b is the bit at the coordinate g(i,b). Let R i a f c
  -- say that up to the place a the function f gives the entries of c for the i-th sequence.
  let R (i : Idx ξ) (a : Idx β) (f : Idx β → BitName L) (c : C) : Prop :=
    ∀ b ≤ a, ∃ m, (θ c).2.lookup (g (i, b)) = some m ∧ (bitPosetOn π).le (θ c).1 m (f b)
  have mono {i a f} {c d : C} (l : d ≤ c) (h : R i a f c) : R i a f d := fun b k ↦
    let ⟨m, e, s⟩ := h b k
    let ⟨n, e', s'⟩ := (θ.mono l).2 _ m e
    ⟨n, e', (bitPosetOn π).trans s' ((bitPosetOn π).mono (θ.mono l).1 s)⟩
  -- Every condition can be extended to one for which there is such an f.
  have dense (i a c) : ∃ d ≤ c, ∃ f, R i a f d := by
    obtain ⟨q, l, h⟩ := enter big (θ c) ((fun b ↦ g (i, b)) '' Iic a)
      (mk_image_le.trans_lt (mk_Iic_lt big a)) fun _ ↦ .const L (ULift.up false)
    obtain ⟨d, k, e⟩ := θ.lift c q l
    refine ⟨d, k, fun b ↦ (q.2.lookup (g (i, b))).getD (.const L (ULift.up false)), fun b hb ↦ ?_⟩
    obtain ⟨n, u, _⟩ := h (g (i, b)) ⟨b, hb, rfl⟩
    obtain ⟨n', u', s⟩ := e.2 _ n u
    exact ⟨n', u', by simp only [u]; exact s⟩
  refine ⟨⟨fun i ↦ ⟨R i, mono, fun ab hf hh t ta ↦ ?_⟩, dense, fun i j ne c ↦ ?_⟩⟩
  · obtain ⟨n, e, s⟩ := hf t ta
    obtain ⟨n', e', s'⟩ := hh t (ta.trans ab)
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact along_same ((bitPosetOn π).trans (bitPoset_isSymmetric s) s')
  -- Let i and j be different sequences. As c has fewer than β entries, there is a place b at which
  -- neither of them has an entry yet. There we enter two different bits.
  have small (i) : #((fun a ↦ g (i, a)) ⁻¹' (θ c).2.dom) < β := (mk_preimage_of_injective _ _
    fun _ _ e ↦ congrArg Prod.snd (g.injective e)).trans_lt (θ c).2.mk_dom_lt
  obtain ⟨b, _, out⟩ := not_subset.mp fun h : (univ : Set (Idx β)) ⊆
      (fun a ↦ g (i, a)) ⁻¹' (θ c).2.dom ∪ (fun a ↦ g (j, a)) ⁻¹' (θ c).2.dom ↦
    ((mk_union_le _ _).trans_lt (add_lt_of_lt big (small i) (small j))).not_ge
      ((mk_ord_toType _).ge.trans (mk_univ.ge.trans (mk_le_mk_of_subset h)))
  have sep : g (i, b) ≠ g (j, b) := fun e ↦ ne (congrArg Prod.fst (g.injective e))
  obtain ⟨q, l, hq⟩ := enter big (θ c) {g (i, b), g (j, b)} (mk_insert_le.trans_lt (add_lt_of_lt big
    ((mk_singleton _).trans_lt (one_lt_aleph0.trans_le big)) (one_lt_aleph0.trans_le big)))
    fun x ↦ .const L (ULift.up (decide (x = g (j, b))))
  obtain ⟨c₁, l₁, cq⟩ := θ.lift c q l
  obtain ⟨c₂, l₂, f, hf⟩ := dense i b c₁
  obtain ⟨c₃, l₃, f', hf'⟩ := dense j b c₂
  have hf := mono l₃ hf
  have entry {k h} (hk : g (k, b) ∈ ({g (i, b), g (j, b)} : Set (Idx ξ)))
      (no : g (k, b) ∉ (θ c).2.dom) (hh : R k b h c₃) : BinaryTree.BitsAgree (along (toP θ))
        c₃ (h b) (.const L (ULift.up (decide (g (k, b) = g (j, b))))) := by
    obtain ⟨n, u, v⟩ := hq _ hk
    obtain ⟨n₁, e, s⟩ := hh b le_rfl
    obtain ⟨n₂, e', s'⟩ := ((θ.mono (l₃.trans l₂)).trans cq).2 _ n u
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact v no ▸ along_same ((bitPosetOn π).trans (bitPoset_isSymmetric s) s')
  -- So the bits at b are not forced to be equal. Let a be the first place where this is true.
  have bad : ¬BinaryTree.BitsAgree (along (toP θ)) c₃ (f b) (f' b) := fun h ↦ by
    have := ((entry (.inl rfl) (fun k ↦ out (.inl k)) hf).symm.trans h).trans
      (entry (.inr rfl) (fun k ↦ out (.inr k)) hf') c₃ le_rfl _ _ rfl rfl
    simp [sep] at this
  obtain ⟨a, ha, before⟩ : ∃ a, ¬BinaryTree.BitsAgree (along (toP θ)) c₃ (f a) (f' a) ∧
      ∀ t < a, BinaryTree.BitsAgree (along (toP θ)) c₃ (f t) (f' t) :=
    let D := {a | ¬BinaryTree.BitsAgree (along (toP θ)) c₃ (f a) (f' a)}
    ⟨_, wellFounded_lt.min_mem D ⟨b, bad⟩, fun t ht ↦ not_not.mp fun h ↦
      wellFounded_lt.not_lt_min D (show t ∈ D from h) ht⟩
  have ab : a ≤ b := not_lt.mp fun h ↦ bad (before b h)
  simp only [BinaryTree.BitsAgree, not_forall] at ha
  obtain ⟨r, hr, x, y, rx, ry, xy⟩ := ha
  exact ⟨r, ((hr.trans l₃).trans l₂).trans l₁, a, f, f', fun t ta ↦ mono hr hf t (ta.trans ab),
    fun t ta ↦ mono hr hf' t (ta.trans ab), fun t ta ↦ (before t ta).mono hr, x, y, xy, rx, ry⟩

/-- Let a > β be inaccessible, and let there be fewer than a names for bits over L. Then there are
fewer than a addresses. -/
theorem card_address_lt {a : Cardinal.{u}} (big : a.IsInaccessible) (lt : β < a)
    (few : #(BitName L) < a) : #(BinaryTree.Address (Idx β) (BitName L)) < a := by
  rw [mk_sigma]
  apply sum_lt_of_isRegular big.isRegular ((mk_ord_toType _).le.trans_lt lt)
  intro b
  exact mk_pi_lt big ((mk_predecessors_lt β b).trans lt) (fun _ ↦ few)

end CohenByNames

end TreeProperty
