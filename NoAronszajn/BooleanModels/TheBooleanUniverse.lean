module

public import TauCeti.SetTheory.Forcing.BName.FilterQuotient
public import NoAronszajn.BooleanModels.CollapseAndPreservation
public import NoAronszajn.Statement

/-!
# The sets of rank less than κ in a Boolean valued universe

At the end of the proof we have a complete Boolean algebra B and a cardinal κ, and we want to obtain
a model of ZFC. In the usual presentation one takes a generic ultrafilter U on B and lets the model
be V_κ as computed in V[U]. Its elements are given by B-names. We do not need a generic ultrafilter
for this. If U is any ultrafilter on B, then we may identify two names x and y if ‖x = y‖ ∈ U, and
we may say that x belongs to y if ‖x ∈ y‖ ∈ U. In this way the names form a set with a binary
relation. The full quotient may be ill-founded. In `WellFoundedModel` we choose an ultrafilter
for which a countable elementary substructure is well founded.

**The names.** We want to have the sets of rank less than κ only. Which names should we take? The
names of rank less than κ are not enough. For if A is a maximal antichain of size at least κ, then
we may choose a name x_a of rank less than κ for each a ∈ A, and there is a name x which is equal to
x_a with at least the value a; but the rank of x need not be less than κ. So we take all names x
such that, with Boolean value 1, x is equal to some name of rank less than κ, and we require the
same of the elements of x, of their elements, and so on. We call these names small. The model
`Model κ U` consists of the classes of small names.

**The method.** We never argue about a single ultrafilter, but about all of them at the same time. A
statement about the models is a property S of the ultrafilters U. We say that S has a Boolean value
if there is b ∈ B such that S holds exactly for those U which contain b. For example, the statement
that x ∈ y is true in the model of U has the value ‖x ∈ y‖. By the maximum principle everything has
a value which is built up from x ∈ y and x = y with the logical connectives and with quantifiers
over the elements of the model. The tactic `has_value` verifies this. We hardly ever need to know
the value itself; all we need is that there is one.

What do we gain? Here is the rule on which all proofs of the following chapters rest
(`by_cases_iSup`). Suppose that the join of the elements b_i belongs to U. We must not conclude that
some b_i belongs to U, for U need not be generic. But suppose that we want to prove a statement S
which has a value. Then it is enough to prove S for all ultrafilters which contain one of the b_i.
For then the value of S lies above every b_i, and hence above their join. So we may argue as if U
were generic, as long as the statement to be proved has a value. In particular, a statement about
all elements of a set need only be proved for those elements which are given by the name of the set
(`forall_mem`), and a statement about all elements of the model need only be proved for names of
rank less than κ (`forall_of_rank`).

## Main definitions

* `Ultra`: the ultrafilters on B.
* `HasValue`, `val`: a statement has a Boolean value; the value.
* `IsSmall`, `Names`: the small names.
* `Model`, `obj`: the model for an ultrafilter U; its element with the name x.
* `IsHeight`: κ is uncountable, and with Boolean value 1 it is an inaccessible cardinal.
* `family`: the name of a set which is given by a list of fewer than κ names.

## Main results

* `le_iff_ultra`: inequalities in B may be verified in all ultrafilters.
* `exists_name`: the maximum principle: if a statement about x has a value, then one name x is a
  witness in all models in which there is a witness.
* `by_cases_iSup`, `forall_mem`, `forall_family`, `forall_of_rank`: the rules for proofs.
* `isSmall_family`: fewer than κ small names form a small set.
* `ext`, `exists_sep`, `exists_minimal`: Extensionality, Separation and Foundation in the models.
-/

@[expose] public section

open Cardinal Order TauCeti.Forcing Set
open scoped Classical
universe u
noncomputable section

namespace TreeProperty

/-! ### Fewer than κ increasing sequences

Suppose that B preserves the regularity of κ, and let fewer than κ increasing sequences of length κ
in B be given. Then it is true in V^B that there is one index b < κ at which all of them have
reached their limits. For fewer than κ ordinals below κ are bounded.
-/

/-- Let B preserve the regularity of κ, and let s i, for fewer than κ indices i, be increasing
sequences of length κ in B. Then with Boolean value 1 there is b < κ such that every sequence s i
reaches its supremum at b. -/
theorem PreservesRegular.exists_uniform_bound {B X : Type u} [CompleteBooleanAlgebra B]
    {κ : Cardinal.{u}} (h : PreservesRegular B κ) (small : #X < κ) (s : X → Idx κ → B)
    (m : ∀ i, Monotone (s i)) : (⨆ b, ⨅ i, (⨆ c, s i c) ⇨ s i b) = ⊤ := by
  -- Let f i be the name of the least index at which s i becomes true.
  let f (i : X) := firstPart (s i)
  refine top_unique ((h X small f (firstPart_single s)).ge.trans
    (iSup_mono fun b ↦ le_iInf fun i ↦ ?_))
  rw [le_himp_iff, ← firstPart_sup, inf_iSup_eq]
  refine iSup_le fun c ↦ ?_
  rcases le_or_gt b c with l | l
  · exact ((inf_le_inf_right _ (bound_at f i l)).trans (compl_inf_self _).le).trans bot_le
  exact inf_le_right.trans ((firstPart_le _ _).trans (m i l.le))

namespace BV
open TauCeti.Forcing.BName

/-! ### Ultrafilters

An element of B is determined by the ultrafilters which contain it. So inequalities in B may be
verified in all ultrafilters.
-/

section
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- The ultrafilters on B. -/
structure Ultra (B : Type u) [CompleteBooleanAlgebra B] where
  filter : PFilter B
  prime : filter.IsPrime

/-- We write b ∈ U if the ultrafilter U contains b. -/
instance : Membership B (Ultra B) := ⟨fun U b ↦ b ∈ U.filter⟩

variable {U : Ultra B} {b c : B} {S T : Ultra B → Prop}

namespace Ultra

/-- A descending sequence of positive elements is contained in an ultrafilter. -/
theorem of_antitone (p : ℕ → B) (ant : Antitone p) (pos : ∀ n, p n ≠ ⊥) :
    ∃ U : Ultra B, ∀ n, p n ∈ U := by
  let J : Ideal B := {
    carrier := {x | ∃ n, x ≤ (p n)ᶜ}
    lower' := fun _ _ h ⟨n, k⟩ ↦ ⟨n, h.trans k⟩
    nonempty' := ⟨⊥, 0, bot_le⟩
    directed' := by
      rintro x ⟨n, h⟩ y ⟨m, k⟩
      exact ⟨_, ⟨max n m, le_rfl⟩, h.trans (compl_le_compl (ant (le_max_left _ _))),
        k.trans (compl_le_compl (ant (le_max_right _ _)))⟩ }
  have proper : J.IsProper := Ideal.isProper_iff_top_notMem.mpr fun ⟨n, h⟩ ↦
    pos n (compl_eq_top.mp (top_le_iff.mp h))
  obtain ⟨K, jk, max⟩ := proper.exists_le_maximal
  let P := (show K.IsPrime from Ideal.IsMaximal.isPrime).toPrimePair
  refine ⟨⟨P.F, P.F_isPrime⟩, fun n ↦ ?_⟩
  change p n ∈ (P.F : Set B)
  rw [← P.compl_I_eq_F]
  exact P.I_isProper.notMem_of_compl_mem (jk (show (p n)ᶜ ∈ J from ⟨n, le_rfl⟩))

/-- Every nonzero element of B belongs to an ultrafilter. -/
theorem exists_mem (pos : b ≠ ⊥) : ∃ U : Ultra B, b ∈ U := by
  obtain ⟨U, h⟩ := of_antitone (fun _ ↦ b) antitone_const (fun _ ↦ pos)
  exact ⟨U, h 0⟩

/-- An ultrafilter contains with b every c ≥ b. -/
theorem up (h : b ≤ c) (k : b ∈ U) : c ∈ U := PFilter.mem_of_le h k

/-- An ultrafilter contains 1. -/
theorem top_mem : ⊤ ∈ U := PFilter.top_mem (F := U.filter)

/-- It does not contain 0. -/
theorem bot_notMem : ⊥ ∉ U := U.prime.bot_notMem

/-- It contains a meet if and only if it contains both elements. -/
theorem inf_mem : b ⊓ c ∈ U ↔ b ∈ U ∧ c ∈ U := PFilter.inf_mem_iff

/-- It contains a join if and only if it contains one of the two elements. -/
theorem sup_mem : b ⊔ c ∈ U ↔ b ∈ U ∨ c ∈ U := U.prime.sup_mem_iff

/-- It contains the complement of b if and only if it does not contain b. -/
theorem compl_mem : bᶜ ∈ U ↔ b ∉ U := U.prime.compl_mem_iff_notMem

/-- The same is true for implications. -/
theorem imp_mem : b ⇨ c ∈ U ↔ (b ∈ U → c ∈ U) := U.prime.himp_mem_iff

/-- The same is true for equivalences. -/
theorem iff_mem : bihimp b c ∈ U ↔ (b ∈ U ↔ c ∈ U) := by
  rw [bihimp, inf_mem, imp_mem, imp_mem]
  exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.mpr, h.mp⟩⟩

end Ultra

/-- We have b ≤ c if and only if every ultrafilter which contains b also contains c. -/
theorem le_iff_ultra : b ≤ c ↔ ∀ U : Ultra B, b ∈ U → c ∈ U := by
  refine ⟨fun h U ↦ U.up h, fun h ↦ by_contra fun bad ↦ ?_⟩
  have pos : b ⊓ cᶜ ≠ ⊥ := fun e ↦
    bad (by simpa using le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr e))
  obtain ⟨U, hU⟩ := Ultra.exists_mem pos
  obtain ⟨hb, hc⟩ := Ultra.inf_mem.mp hU
  exact Ultra.compl_mem.mp hc (h U hb)

/-! ### Statements with a Boolean value

A statement about the models is a property of the ultrafilters on B. The statements which have a
Boolean value are closed under the logical connectives.
-/

/-- Say that the statement S has a Boolean value if and only if there is b ∈ B such that S is true
for exactly those ultrafilters which contain b. -/
def HasValue (S : Ultra B → Prop) : Prop := ∃ b : B, ∀ U, S U ↔ b ∈ U

/-- The Boolean value of the statement S. (If S has no value, then this is 0.) -/
def val (S : Ultra B → Prop) : B := if h : HasValue S then h.choose else ⊥

namespace HasValue

/-- The value of S belongs to U if and only if S is true for U. -/
theorem val_mem (h : HasValue S) : val S ∈ U ↔ S U := by
  rw [val, dite_eq_left h]
  exact (h.choose_spec U).symm

/-- If a statement has a Boolean value, then so has its negation. -/
theorem not (h : HasValue S) : HasValue fun U ↦ ¬S U :=
  ⟨(val S)ᶜ, fun _ ↦ by rw [Ultra.compl_mem, h.val_mem]⟩

/-- If two statements have Boolean values, then so has their conjunction. -/
theorem and (h : HasValue S) (k : HasValue T) : HasValue fun U ↦ S U ∧ T U :=
  ⟨val S ⊓ val T, fun _ ↦ by rw [Ultra.inf_mem, h.val_mem, k.val_mem]⟩

/-- The same is true for the disjunction. -/
theorem or (h : HasValue S) (k : HasValue T) : HasValue fun U ↦ S U ∨ T U :=
  ⟨val S ⊔ val T, fun _ ↦ by rw [Ultra.sup_mem, h.val_mem, k.val_mem]⟩

/-- The same is true for the implication. -/
theorem imp (h : HasValue S) (k : HasValue T) : HasValue fun U ↦ S U → T U :=
  ⟨val S ⇨ val T, fun _ ↦ by rw [Ultra.imp_mem, h.val_mem, k.val_mem]⟩

/-- The same is true for the equivalence. -/
theorem iff (h : HasValue S) (k : HasValue T) : HasValue fun U ↦ (S U ↔ T U) :=
  ⟨bihimp (val S) (val T), fun _ ↦ by rw [Ultra.iff_mem, h.val_mem, k.val_mem]⟩

/-- The statement that U contains b has a Boolean value, namely b. -/
theorem of (b : B) : HasValue fun U ↦ b ∈ U := ⟨b, fun _ ↦ Iff.rfl⟩

/-- A statement which does not depend on the ultrafilter has a Boolean value. -/
theorem const (p : Prop) : HasValue fun _ : Ultra B ↦ p := by
  by_cases h : p
  · exact ⟨⊤, fun U ↦ iff_of_true h U.top_mem⟩
  exact ⟨⊥, fun U ↦ iff_of_false h U.bot_notMem⟩

end HasValue
end

/-! ### Small names

We define the small names and show that mixtures of small names are small. This is what we need for
the maximum principle.
-/

section
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}} {x y z : BName.{u, u} B}

/-- The Boolean value of "x is equal to some name of rank less than κ". -/
def smallVal (κ : Cardinal.{u}) (x : BName.{u, u} B) : B :=
  ⨆ y : {y : BName.{u, u} B // y.rank < κ.ord}, eqVal x y.1

/-- Say that x is small if and only if, with Boolean value 1, x is equal to some name of rank less
than κ, and all children of x are small. -/
def IsSmall (κ : Cardinal.{u}) : BName.{u, u} B → Prop
  | .mk ι c w => (∀ i, IsSmall κ (c i)) ∧ smallVal κ (.mk ι c w) = ⊤

/-- The name x is small if its children are small and if, with Boolean value 1, it is equal to some
name of rank less than κ. -/
theorem isSmall_iff : IsSmall κ x ↔ (∀ i, IsSmall κ (x.child i)) ∧ smallVal κ x = ⊤ := by
  cases x; rfl

/-- The names of rank less than κ are small. -/
theorem IsSmall.of_rank (h : x.rank < κ.ord) : IsSmall κ x := by
  induction x with
  | mk ι c w ih =>
    exact isSmall_iff.mpr ⟨fun i ↦ ih i ((rank_child_lt _ i).trans h),
      top_unique (le_iSup_of_le ⟨_, h⟩ (eqVal_self _).ge)⟩

/-- Extensionality with Boolean values: if below b the names x and y have the same elements, then b
≤ ‖x = y‖. -/
theorem le_eqVal {b : B} (h : ∀ z, b ⊓ memVal z x ≤ memVal z y)
    (k : ∀ z, b ⊓ memVal z y ≤ memVal z x) : b ≤ eqVal x y :=
  le_eqVal_iff.mpr ⟨fun i ↦ (inf_le_inf_left _ (weight_le_memVal_child x i)).trans (h _), fun i ↦
    (inf_le_inf_left _ (weight_le_memVal_child y i)).trans (k _)⟩

/-- If x and y are equal, and if x is equal to some name of rank less than κ, then so is y. -/
theorem smallVal_stable (x y : BName.{u, u} B) : eqVal x y ⊓ smallVal κ x ≤ smallVal κ y := by
  rw [smallVal, inf_iSup_eq]
  refine iSup_mono fun z ↦ ?_
  rw [eqVal_comm x y]
  exact eqVal_trans _ _ _

/-- A mixture of small names, for pairwise disjoint coefficients, is small. -/
theorem IsSmall.mix (pos : 0 < κ) {ι : Type u} (b : ι → B) (f : ι → BName.{u, u} B)
    (dis : Pairwise (Function.onFun Disjoint b)) (h : ∀ i, IsSmall κ (f i)) :
    IsSmall κ (mix b f) := by
  rw [mix_def]
  refine isSmall_iff.mpr ⟨fun ⟨i, j⟩ ↦ (isSmall_iff.mp (h i)).1 j, top_unique ?_⟩
  rw [← mix_def]
  -- On b i the mixture is equal to f i, and outside of all b i it is empty.
  let e : BName.{u, u} B := .mk PEmpty (fun x ↦ x.elim) fun x ↦ x.elim
  have r : e.rank < κ.ord := by
    rw [rank_mk, iSup_of_empty]
    exact ord_pos.mpr pos
  have inside : ⨆ i, b i ≤ smallVal κ (BName.mix b f) := iSup_le fun i ↦ by
    have k := smallVal_stable (κ := κ) (f i) (BName.mix b f)
    rw [(isSmall_iff.mp (h i)).2, inf_top_eq, eqVal_comm] at k
    exact (le_eqVal_mix_of_pairwise_disjoint dis i).trans k
  have outside : (⨆ i, b i)ᶜ ≤ smallVal κ (BName.mix b f) := by
    refine le_iSup_of_le ⟨e, r⟩ (le_eqVal (fun u ↦ ?_) fun u ↦ ?_)
    · rw [memVal_mix, inf_iSup_eq]
      refine iSup_le fun i ↦ ?_
      rw [← inf_assoc]
      exact (inf_le_left.trans ((inf_le_inf_left _ (le_iSup b i)).trans
        (compl_inf_self _).le)).trans bot_le
    rw [memVal_mk, iSup_of_empty (ι := PEmpty), inf_bot_eq]
    exact bot_le
  exact sup_compl_eq_top.ge.trans (sup_le inside outside)

end

/-! ### The models

For every ultrafilter U the small names give a set with a binary relation. We assume from now on
that κ is uncountable, and that with Boolean value 1 it is an inaccessible cardinal.
-/

/-- Say that κ is a possible height of our models if and only if κ is uncountable, B preserves the
regularity of κ, and it has the Boolean value 1 that every set of size less than κ has fewer than κ
subsets. (The last property will be used only to cover the elements of a set by a short list of
names. From this we derive the axiom of Replacement, and that there is an uncountable ordinal.) -/
class IsHeight (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop where
  large : ℵ₀ < κ
  regular : PreservesRegular B κ
  few : ∀ X : Type u, #X < κ → fewVal B κ X = ⊤

section
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

/-- The set of all small names. -/
def smallNames (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Set (BName.{u, u} B) :=
  {x | IsSmall κ x}

/-- The small names, as a type. -/
abbrev Names (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] := ↥(smallNames κ B)

/-- The model of an ultrafilter U: the classes of small names, where x and y have the same class if
and only if ‖x = y‖ ∈ U. -/
abbrev Model (κ : Cardinal.{u}) (U : Ultra B) := FilterQuotient (smallNames κ B) U.filter

/-- The membership relation of the model. -/
def Mem {U : Ultra B} (x y : Model κ U) : Prop :=
  FirstOrder.Language.Structure.RelMap FirstOrder.Language.mem ![x, y]

/-- The element of the model with the name x. -/
def obj (U : Ultra B) (x : Names κ B) : Model κ U := FilterQuotient.mk U.filter x

variable {U : Ultra B} {x y : Names κ B} {S : (U : Ultra B) → Model κ U → Prop}

/-- Every element of the model has a small name. -/
theorem obj_surjective (z : Model κ U) : ∃ x, obj U x = z := FilterQuotient.mk_surjective z

/-- Two names give the same element of the model if and only if the value of their equality belongs
to U. -/
theorem obj_eq : obj U x = obj U y ↔ eqVal x.1 y.1 ∈ U := FilterQuotient.mk_eq_mk

/-- The same is true for membership. -/
theorem obj_mem : Mem (obj U x) (obj U y) ↔ memVal x.1 y.1 ∈ U := by
  have h : ![obj U x, obj U y] = fun i ↦ FilterQuotient.mk U.filter (![x, y] i) :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  unfold Mem
  rw [h]
  exact FilterQuotient.relMap_mk _ ![x, y]

variable [k : IsHeight κ B]

include k in
/-- The height is not zero. -/
theorem height_pos : 0 < κ := aleph0_pos.trans k.large

/-- (The maximum principle) Let S be a statement about an element of the model which has a Boolean
value for every name. Then there is one name x such that S is true for x in every model in which it
is true for some element. -/
theorem exists_name (h : ∀ x, HasValue fun U ↦ S U (obj U x)) :
    ∃ x, ∀ U, (∃ z, S U z) → S U (obj U x) := by
  let p (x : Names κ B) := val fun U ↦ S U (obj U x)
  let q (x : BName.{u, u} B) : B := ⨆ hx : x ∈ smallNames κ B, p ⟨x, hx⟩
  have e (x : Names κ B) : q x.1 = p x := iSup_pos x.2
  -- The value of S respects equality. So its supremum is attained.
  obtain ⟨x, hx, m⟩ := exists_mem_eq_biSup (D := smallNames κ B) (φ := q)
    (fun _ b f d h ↦ IsSmall.mix (height_pos (B := B)) b f d h) fun x hx y hy ↦ by
      rw [e ⟨x, hx⟩, e ⟨y, hy⟩]
      refine le_iff_ultra.mpr fun V k ↦ ?_
      obtain ⟨a, b⟩ := Ultra.inf_mem.mp k
      rw [(h _).val_mem] at b ⊢
      rwa [← obj_eq (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) |>.mpr a]
  refine ⟨⟨x, hx⟩, fun U ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := obj_surjective z
  refine (h _).val_mem.mp (U.up ?_ ((h z).val_mem.mpr hz))
  change p z ≤ p ⟨x, hx⟩
  rw [← e ⟨x, hx⟩, ← e z, m]
  exact le_iSup₂_of_le z.1 z.2 le_rfl

namespace HasValue

/-- If a statement on elements of the model has a Boolean value for every name, then so has the
statement that it is true for some element. -/
theorem ex (h : ∀ x, HasValue fun U ↦ S U (obj U x)) : HasValue fun U ↦ ∃ x, S U x := by
  obtain ⟨x, hx⟩ := exists_name h
  exact ⟨_, fun U ↦ Iff.trans ⟨hx U, fun k ↦ ⟨_, k⟩⟩ (h x).val_mem.symm⟩

/-- The same is true for the statement that it is true for all elements. -/
theorem all (h : ∀ x, HasValue fun U ↦ S U (obj U x)) : HasValue fun U ↦ ∀ x, S U x := by
  simpa only [not_exists, not_not] using (ex (S := fun U x ↦ ¬S U x) fun x ↦ (h x).not).not

omit k in
/-- Membership of two elements with given names has a Boolean value. -/
theorem mem (x y : Names κ B) : HasValue fun U ↦ Mem (obj U x) (obj U y) := ⟨_, fun _ ↦ obj_mem⟩

omit k in
/-- The same is true for equality. -/
theorem eq (x y : Names κ B) : HasValue fun U ↦ obj U x = obj U y := ⟨_, fun _ ↦ obj_eq⟩

/-- Every formula has a Boolean value. -/
theorem formula {n : ℕ} (φ : NoAronszajn.Formula n) (v : Fin n → Names κ B) :
    HasValue fun U ↦ φ.Holds Mem fun i ↦ obj U (v i) := by
  induction φ with
  | mem i j => exact .mem _ _
  | eq i j => exact .eq _ _
  | not φ ih => exact (ih v).not
  | and φ ψ h k => exact (h v).and (k v)
  | ex φ ih =>
    refine .ex fun x ↦ ?_
    convert ih (Fin.snoc (α := fun _ ↦ Names κ B) v x) using 3 with U
    exact (Fin.comp_snoc _ _ _).symm

end HasValue

end

/-- The tactic `has_value` proves that a statement has a Boolean value. It follows the way in which
the statement is built up from membership and equality, and it uses the hypotheses. -/
macro "has_value" : tactic => `(tactic| (intros; repeat' first
  | exact HasValue.mem _ _ | exact HasValue.eq _ _ | exact HasValue.of _ | exact HasValue.const _
  | assumption | apply HasValue.and | apply HasValue.or | apply HasValue.iff | apply HasValue.not
  | apply HasValue.imp | (apply HasValue.all; intro) | (apply HasValue.ex; intro)
  | apply_assumption))

/-! ### The rules for proofs

Now we can formulate the rules which were announced in the introduction. In each of them the
statement to be proved must have a Boolean value.
-/

section
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}} {U : Ultra B}

/-- (Proof by cases) Suppose that the join of the elements b i belongs to U. A statement which has a
Boolean value is true for U if it is true for every ultrafilter which contains some b i. -/
theorem by_cases_iSup {S : Ultra B → Prop} {ι : Sort*} {b : ι → B}
    (h : ∀ i (V : Ultra B), b i ∈ V → S V)
    (m : (⨆ i, b i) ∈ U) (v : HasValue S := by has_value) : S U :=
  v.val_mem.mp (U.up (iSup_le fun i ↦ le_iff_ultra.mpr fun V k ↦ v.val_mem.mpr (h i V k)) m)

/-- Suppose that every ultrafilter for which the statement H is true contains all elements b i. If H
has a Boolean value and is true for U, then the meet of the b i belongs to U. -/
theorem iInf_mem {H : Ultra B → Prop} {ι : Sort*} {b : ι → B}
    (h : ∀ i (V : Ultra B), H V → b i ∈ V) (hU : H U) (v : HasValue H := by has_value) :
    (⨅ i, b i) ∈ U :=
  U.up (le_iInf fun i ↦ le_iff_ultra.mpr fun V k ↦ h i V (v.val_mem.mp k)) (v.val_mem.mpr hU)

/-- The children of a small name are small. -/
def child (x : Names κ B) (i : x.1.Index) : Names κ B := ⟨x.1.child i, (isSmall_iff.mp x.2).1 i⟩

/-- A child of x belongs to x if its weight belongs to U. -/
theorem child_mem {x : Names κ B} {i : x.1.Index} (h : x.1.weight i ∈ U) :
    Mem (obj U (child x i)) (obj U x) :=
  obj_mem.mpr (U.up (weight_le_memVal_child _ _) h)

variable {S : (U : Ultra B) → Model κ U → Prop}

/-- A statement which has a Boolean value is true for all elements of x if it is true for the
children of x, each on its weight. -/
theorem forall_mem {x : Names κ B} (c : ∀ i V, x.1.weight i ∈ V → S V (obj V (child x i)))
    {z : Model κ U} (m : Mem z (obj U x))
    (v : ∀ y, HasValue fun U ↦ S U (obj U y) := by has_value) : S U z := by
  obtain ⟨z, rfl⟩ := obj_surjective z
  rw [obj_mem, memVal_def] at m
  apply by_cases_iSup ?_ m
  intro i V k
  obtain ⟨a, b⟩ := Ultra.inf_mem.mp k
  have e : obj V z = obj V (child x i) := obj_eq.mpr b
  exact e ▸ c i V a

/-- A statement which has a Boolean value is true for all elements of the model if it is true for
those with a name of rank less than κ. -/
theorem forall_of_rank
    (c : ∀ (x : BName.{u, u} B) (r : x.rank < κ.ord) V, S V (obj V ⟨x, .of_rank r⟩))
    (z : Model κ U) (v : ∀ y, HasValue fun U ↦ S U (obj U y) := by has_value) : S U z := by
  obtain ⟨z, rfl⟩ := obj_surjective z
  apply by_cases_iSup ?_ (U.up (isSmall_iff.mp z.2).2.ge U.top_mem)
  intro y V k
  have e : obj V z = obj V ⟨y.1, .of_rank y.2⟩ := obj_eq.mpr k
  exact e ▸ c _ y.2 V

/-! ### Extensionality, Separation and Foundation

A subset of x is given by the children of x with smaller weights. For the proof of Foundation we
argue by induction on the rank of names.
-/

/-- A subset of a small set is small. -/
theorem smallVal_mono {x y : BName.{u, u} B} (h : ∀ u, memVal u y ≤ memVal u x) :
    smallVal κ x ≤ smallVal κ y := by
  -- If x is equal to z, then y is equal to the subset of z which consists of the elements of y.
  refine iSup_le fun ⟨z, hz⟩ ↦ ?_
  let z' : BName.{u, u} B := .mk z.Index z.child fun j ↦ memVal (z.child j) y
  have r : z'.rank < κ.ord := by
    rw [rank_def] at hz ⊢
    exact hz
  refine le_iSup_of_le ⟨z', r⟩ (le_eqVal (fun u ↦ ?_) fun u ↦ ?_)
  · have a : eqVal x z ⊓ memVal u y ≤ memVal u z :=
      (inf_le_inf_left _ (h u)).trans (memVal_congr_right u x z)
    refine (le_inf a inf_le_right).trans ?_
    rw [memVal_def u z, iSup_inf_eq, memVal_mk]
    refine iSup_mono fun j ↦ le_inf ?_ (inf_le_left.trans inf_le_right)
    exact (inf_le_inf_right _ inf_le_right).trans (memVal_congr_left _ _ _)
  refine inf_le_right.trans ?_
  rw [memVal_mk]
  refine iSup_le fun j ↦ ?_
  rw [inf_comm, eqVal_comm]
  exact memVal_congr_left _ _ _

/-- (Separation) For every small name x and every statement S which has a Boolean value there is a
name for the set of all y ∈ x for which S is true. -/
theorem exists_sep (x : Names κ B) (v : ∀ y, HasValue fun U ↦ S U (obj U y) := by has_value) :
    ∃ z : Names κ B, ∀ U y, Mem y (obj U z) ↔ Mem y (obj U x) ∧ S U y := by
  let z : BName.{u, u} B := .mk x.1.Index x.1.child fun i ↦
    x.1.weight i ⊓ val fun U ↦ S U (obj U (child x i))
  have small : IsSmall κ z := by
    refine isSmall_iff.mpr ⟨fun i ↦ (child x i).2, top_unique ((isSmall_iff.mp x.2).2.ge.trans
      (smallVal_mono fun u ↦ ?_))⟩
    rw [memVal_mk, memVal_def]
    exact iSup_mono fun i ↦ inf_le_inf_right _ inf_le_left
  refine ⟨⟨z, small⟩, fun U y ↦ ⟨fun m ↦ ?_, fun ⟨m, s⟩ ↦ ?_⟩⟩
  · apply forall_mem ?_ m
    intro i V k
    obtain ⟨a, b⟩ := Ultra.inf_mem.mp k
    exact ⟨child_mem a, (v _).val_mem.mp b⟩
  revert s
  apply forall_mem ?_ m
  intro i V k s
  exact child_mem (x := ⟨z, small⟩) (i := i) (Ultra.inf_mem.mpr ⟨k, (v _).val_mem.mpr s⟩)

variable [k : IsHeight κ B]

/-- (Extensionality) Two elements of the model with the same elements are equal. -/
theorem ext {x y : Model κ U} (h : ∀ z, Mem z x ↔ Mem z y) : x = y := by
  obtain ⟨x, rfl⟩ := obj_surjective x
  obtain ⟨y, rfl⟩ := obj_surjective y
  have v : HasValue fun U ↦ ∀ z, Mem z (obj U x) ↔ Mem z (obj U y) := by has_value
  refine obj_eq.mpr (U.up (le_eqVal_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩) (v.val_mem.mpr h))
  all_goals
    refine le_iff_ultra.mpr fun V m ↦ ?_
    obtain ⟨a, b⟩ := Ultra.inf_mem.mp m
  · exact obj_mem.mp ((v.val_mem.mp a (obj V (child x i))).mp (child_mem b))
  exact obj_mem.mp ((v.val_mem.mp a (obj V (child y i))).mpr (child_mem b))

/-- (Foundation) If x has an element, then it has an element y such that no element of y belongs to
x. -/
theorem exists_minimal {x y : Model κ U} (h : Mem y x) :
    ∃ y, Mem y x ∧ ∀ z, Mem z y → ¬Mem z x := by
  obtain ⟨x, rfl⟩ := obj_surjective x
  obtain ⟨y, rfl⟩ := obj_surjective y
  induction e : y.1.rank using WellFoundedLT.induction generalizing y U with
  | ind r ih =>
    -- If some element of y belongs to x, then we may use the induction hypothesis for the children
    -- of y.
    subst e
    by_cases e : ∃ z, Mem z (obj U y) ∧ Mem z (obj U x)
    · obtain ⟨z, hz, m⟩ := e
      clear h
      revert m
      apply forall_mem ?_ hz
      exact fun i V _ m ↦ ih _ (rank_child_lt _ i) (child y i) m rfl
    exact ⟨_, h, fun z hz k ↦ e ⟨z, hz, k⟩⟩

/-! ### Sets which are given by a list of names

Let fewer than κ small names f i be given, and for every i a value w i. Then there is a name of the
set to which f i belongs with the value w i. It is small. For every f i is equal to a name of rank
less than κ, and by the regularity of κ there is, with Boolean value 1, a common bound for the ranks
of these names.
-/

omit k in
/-- A mixture of names of rank at most o has rank at most o. -/
theorem rank_mix_le {ι : Type u} {b : ι → B} {f : ι → BName.{u, u} B} {o : Ordinal.{u}}
    (h : ∀ i, (f i).rank ≤ o) : (mix b f).rank ≤ o := by
  rw [mix_def, rank_le_iff]
  exact fun ⟨i, j⟩ ↦ rank_le_iff.mp (h i) j

/-- The name whose children are fewer than κ small names is small. -/
theorem isSmall_family {I : Type u} (size : #I < κ) (f : I → Names κ B) (w : I → B) :
    IsSmall κ (.mk I (fun i ↦ (f i).1) w) := by
  refine isSmall_iff.mpr ⟨fun i ↦ (f i).2, top_unique ?_⟩
  -- Let r i b be the value of "f i is equal to a name of rank at most b". With Boolean value 1
  -- there is b < κ such that r i b holds for all i.
  let r (i : I) (b : Idx κ) : B := ⨆ y : {y : BName.{u, u} B // y.rank ≤ b}, eqVal (f i).1 y.1
  have all (i) : ⨆ b, r i b = ⊤ := top_unique <| (isSmall_iff.mp (f i).2).2.ge.trans <|
    iSup_le fun y ↦ le_iSup_of_le (Ordinal.ToType.mk ⟨_, y.2⟩) (le_iSup_of_le ⟨y.1, by simp⟩ le_rfl)
  have t := k.regular.exists_uniform_bound size r fun i b c l ↦ iSup_le fun y ↦
    le_iSup_of_le ⟨y.1, y.2.trans (Ordinal.ToType.mk.symm.monotone l)⟩ le_rfl
  simp only [all, top_himp] at t
  refine t.ge.trans (iSup_le fun b ↦ ?_)
  -- For every i we choose a name g i of rank at most b for which ‖f i = g i‖ is as large as
  -- possible. The set which is given by the names g i has rank at most b + 1.
  choose g l m using fun i ↦ exists_mem_eq_biSup (D := {y : BName.{u, u} B | y.rank ≤ b})
    (φ := fun y ↦ eqVal (f i).1 y) (fun _ _ _ _ h ↦ rank_mix_le h) fun x _ y _ ↦ by
      rw [inf_comm]
      exact eqVal_trans _ _ _
  have lt : (BName.mk I g w).rank < κ.ord := by
    refine lt_of_le_of_lt (rank_le_iff.mpr fun i ↦ lt_succ_of_le (l i)) ?_
    exact (isSuccLimit_ord k.large.le).succ_lt b.toOrd.2
  refine le_iSup_of_le ⟨_, lt⟩ (le_eqVal_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩)
  all_goals
    have a : ⨅ i, r i b ≤ eqVal (f i).1 (g i) := (iInf_le _ i).trans
      ((iSup_subtype' (p := fun y : BName.{u, u} B ↦ y.rank ≤ b)
        (f := fun y _ ↦ eqVal (f i).1 y)).ge.trans (m i).ge)
    rw [inf_comm]
  · exact (inf_le_inf_left _ a).trans ((memVal_mk _ _ _).ge.trans' (le_iSup (fun j ↦
      w j ⊓ eqVal (f i).1 (g j)) i))
  rw [eqVal_comm] at a
  exact (inf_le_inf_left _ a).trans ((memVal_mk _ _ _).ge.trans' (le_iSup (fun j ↦
      w j ⊓ eqVal (g i) (f j).1) i))

/-- The name of the set to which f i belongs with the value w i, for fewer than κ indices i. (If
there are more, then this is the empty set.) -/
def family {I : Type u} (f : I → Names κ B) (w : I → B) : Names κ B :=
  if h : #I < κ then ⟨.mk I (fun i ↦ (f i).1) w, isSmall_family h f w⟩ else
    ⟨.mk PEmpty (fun x ↦ x.elim) fun x ↦ x.elim, .of_rank (by
      rw [rank_mk, iSup_of_empty]; exact ord_pos.mpr (height_pos (B := B)))⟩

variable {I : Type u} (size : #I < κ) {f : I → Names κ B} {w : I → B}

include size in
/-- In the model of U the element y belongs to the family if and only if U contains the join of all
values of "w i, and y is equal to f i". -/
theorem mem_family_iff {y : Names κ B} :
    Mem (obj U y) (obj U (family f w)) ↔ (⨆ i, w i ⊓ eqVal y.1 (f i).1) ∈ U := by
  rw [obj_mem, family, dite_eq_left size, memVal_mk]

include size in
/-- If w i ∈ U, then f i belongs to the family. -/
theorem mem_family (i : I) (h : w i ∈ U) : Mem (obj U (f i)) (obj U (family f w)) :=
  (mem_family_iff size).mpr (U.up (le_iSup_of_le i (le_inf le_rfl
    (le_top.trans (eqVal_self _).ge))) h)

include size in
/-- A statement which has a Boolean value is true for all elements of the family if it is true for
the f i, each on w i. -/
theorem forall_family (c : ∀ i V, w i ∈ V → S V (obj V (f i))) {z : Model κ U}
    (m : Mem z (obj U (family f w))) (v : ∀ y, HasValue fun U ↦ S U (obj U y) := by has_value) :
    S U z := by
  obtain ⟨z, rfl⟩ := obj_surjective z
  apply by_cases_iSup ?_ ((mem_family_iff size).mp m)
  intro i V k
  obtain ⟨a, b⟩ := Ultra.inf_mem.mp k
  exact obj_eq.mpr b ▸ c i V a

/-- No element of the model belongs to itself. -/
theorem not_mem_self (x : Model κ U) : ¬Mem x x := by
  obtain ⟨x, rfl⟩ := obj_surjective x
  intro m
  have size : #PUnit.{u + 1} < κ := (mk_punit.trans_lt one_lt_aleph0).trans
    k.large
  obtain ⟨y, h, no⟩ := exists_minimal (mem_family size (f := fun _ ↦ x) (w := ⊤) ⟨⟩ U.top_mem)
  have e : y = obj U x := by
    apply forall_family size ?_ h
    exact fun _ _ _ ↦ rfl
  exact no _ (e ▸ m) (e ▸ h)

end

end BV
end TreeProperty
