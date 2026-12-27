module

public import Mathlib.SetTheory.ZFC.VonNeumann
public import NoAronszajn.Statement

/-!
# The definition of Vopěnka cardinals

`isVopenka_iff_textbook`: `NoAronszajn.IsVopenka` is equivalent to a literal transcription of the
textbook definition (Jech, Kanamori): `T` is strongly inaccessible, and in every set of `T` many
structures for one language of size less than `T`, whose domains are non-empty elements of `V_T`,
there are two different members one of which is elementarily embeddable in the other.
-/

@[expose] public section

open Cardinal FirstOrder Ordinal
set_option linter.style.haveILetI false
universe u

namespace NoAronszajnTests

open NoAronszajn

def TextbookVopenka (T : Cardinal.{u}) : Prop :=
  (ℵ₀ < T ∧ T.IsRegular ∧ ∀ c < T, 2 ^ c < T) ∧
  ∀ L : Language.{u, u}, L.card < T →
    ∀ C : Set (Σ x : ZFSet.{u}, L.Structure x),
      (∀ A ∈ C, A.1 ∈ ZFSet.vonNeumann T.ord ∧ A.1.Nonempty) →
      #C = Cardinal.lift.{u + 1} T →
      ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ Nonempty (@Language.ElementaryEmbedding L A.1 B.1 A.2 B.2)

theorem inaccessible_iff (T : Cardinal.{u}) :
    T.IsInaccessible ↔ ℵ₀ < T ∧ T.IsRegular ∧ ∀ c < T, 2 ^ c < T := by
  constructor
  · intro h; exact ⟨h.aleph0_lt, h.isRegular, fun c hc ↦ h.isStrongPrelimit hc⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2.le_cof_ord, fun c hc ↦ h3 c hc⟩

theorem isVopenka_of_textbook {T : Cardinal.{u}} (h : TextbookVopenka T) : IsVopenka T := by
  classical
  obtain ⟨hT, h⟩ := h
  refine ⟨(inaccessible_iff T).2 hT, fun L I S inst hL hI hS ↦ ?_⟩
  haveI : Infinite I := by rw [Cardinal.infinite_iff, hI]; exact hT.1.le
  -- structures with empty universe: fewer than `T` isomorphism types
  by_cases hE : ∃ i j, i ≠ j ∧ IsEmpty (S i) ∧ IsEmpty (S j) ∧
      ∀ R : L.Relations 0, Language.Structure.RelMap R (default : Fin 0 → S i) ↔
        Language.Structure.RelMap R (default : Fin 0 → S j)
  · obtain ⟨i, j, hij, hi, hj, hR⟩ := hE
    refine ⟨i, j, hij, ⟨Language.Equiv.toElementaryEmbedding
      { toFun := fun x ↦ hi.elim x, invFun := fun x ↦ hj.elim x, left_inv := fun x ↦ hi.elim x,
        right_inv := fun x ↦ hj.elim x, map_fun' := ?_, map_rel' := ?_ }⟩⟩
    · intro n f x; exact hi.elim (Language.Structure.funMap f x)
    · intro n R x
      cases n with
      | zero =>
        rw [Subsingleton.elim x default]
        refine Iff.trans ?_ (hR R).symm
        rw [Subsingleton.elim (_ ∘ _ : Fin 0 → S j) default]
      | succ n => exact hi.elim (x 0)
  -- almost all universes are non-empty
  have hJ : #({i | IsEmpty (S i)}ᶜ : Set I) = T := by
    rw [← hI]
    refine Cardinal.mk_compl_of_infinite _ ?_
    rw [hI]
    refine lt_of_le_of_lt (b := 2 ^ #(L.Relations 0)) ?_ (hT.2.2 _ (lt_of_le_of_lt ?_ hL))
    · rw [← Cardinal.mk_set]
      refine Cardinal.mk_le_of_injective (f := fun i : {i | IsEmpty (S i)} ↦
        {R : L.Relations 0 | Language.Structure.RelMap R (default : Fin 0 → S i.1)}) ?_
      intro i j e
      by_contra hij
      exact hE ⟨i.1, j.1, fun e' ↦ hij (Subtype.ext e'), i.2, j.2, fun R ↦ Set.ext_iff.1 e R⟩
    · exact Cardinal.mk_le_of_injective (f := fun R : L.Relations 0 ↦ (Sum.inr ⟨0, R⟩ : L.Symbols))
        (fun a b e ↦ by simpa using e)
  -- copies in `V_T`
  let x : I → ZFSet.{u} := fun i ↦ (#(S i)).ord.toZFSet
  have hx : ∀ i, Nonempty (S i ≃ x i) := fun i ↦ by
    apply Cardinal.lift_mk_eq'.1
    rw [ZFSet.cardinalMk_coe_sort, card_toZFSet, card_ord]; simp
  let e : ∀ i, S i ≃ x i := fun i ↦ (hx i).some
  let F : I → Σ x : ZFSet.{u}, L.Structure x := fun i ↦ ⟨x i, (e i).inducedStructure⟩
  have back : ∀ i j, Nonempty (@Language.ElementaryEmbedding L (F i).1 (F j).1 (F i).2 (F j).2) →
      Nonempty (S i ↪ₑ[L] S j) := by
    rintro i j ⟨f⟩
    letI := (F i).2; letI := (F j).2
    exact ⟨((e j).inducedStructureEquiv (L := L)).symm.toElementaryEmbedding.comp
      (f.comp ((e i).inducedStructureEquiv (L := L)).toElementaryEmbedding)⟩
  by_cases hinj : Function.Injective (fun i : ({i | IsEmpty (S i)}ᶜ : Set I) ↦ F i.1)
  · obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij, hf⟩ :=
      h L hL (Set.range fun i : ({i | IsEmpty (S i)}ᶜ : Set I) ↦ F i.1)
      (by
        rintro _ ⟨i, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [ZFSet.mem_vonNeumann]
          show (#(S i)).ord.toZFSet.rank < _
          rw [rank_toZFSet]; exact ord_lt_ord.2 (hS _)
        · obtain ⟨s⟩ := not_isEmpty_iff.1 i.2
          exact ⟨_, (e i s).2⟩)
      (by
        have := Cardinal.mk_range_eq_of_injective hinj
        rw [hJ] at this
        rw [← this]; exact (Cardinal.lift_id'.{u, u+1} _).symm)
    exact ⟨i, j, fun e' ↦ hij (by show F i.1 = F j.1; rw [e']), back _ _ hf⟩
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hF, hij⟩ := hinj
    refine ⟨i, j, fun e' ↦ hij (Subtype.ext e'), back _ _ ?_⟩
    have : ∀ A B : (Σ x : ZFSet.{u}, L.Structure x), A = B →
        Nonempty (@Language.ElementaryEmbedding L A.1 B.1 A.2 B.2) := by
      rintro A _ rfl
      letI := A.2
      exact ⟨Language.ElementaryEmbedding.refl L A.1⟩
    exact this _ _ hF

theorem textbook_of_isVopenka {T : Cardinal.{u}} (h : IsVopenka T) : TextbookVopenka T := by
  classical
  obtain ⟨hT, h⟩ := h
  refine ⟨(inaccessible_iff T).1 hT, fun L hL C hC hCT ↦ ?_⟩
  obtain ⟨I, rfl⟩ : ∃ I : Type u, #I = T := ⟨T.out, Cardinal.mk_out T⟩
  obtain ⟨k⟩ : Nonempty (I ≃ C) := by
    apply Cardinal.lift_mk_eq'.1
    rw [hCT]; simp
  let S : I → Type u := fun i ↦ Shrink.{u} (k i).1.1
  letI inst0 : ∀ i, L.Structure (k i).1.1 := fun i ↦ (k i).1.2
  letI inst : ∀ i, L.Structure (S i) := fun i ↦ (equivShrink (k i).1.1).inducedStructure
  obtain ⟨i, j, hij, ⟨f⟩⟩ := h L I S hL rfl (fun i ↦ by
    have h1 := (hC _ (k i).2).1
    rw [ZFSet.mem_vonNeumann] at h1
    calc #(S i) = (k i).1.1.card := rfl
      _ ≤ (ZFSet.vonNeumann (k i).1.1.rank).card := ZFSet.card_mono (ZFSet.subset_vonNeumann_self _)
      _ = preBeth (k i).1.1.rank := ZFSet.card_vonNeumann _
      _ < preBeth (#I).ord := preBeth_strictMono h1
      _ = #I := hT.preBeth_ord)
  refine ⟨_, (k i).2, _, (k j).2, fun e ↦ hij (k.injective (Subtype.ext e)), ⟨?_⟩⟩
  exact ((equivShrink (k j).1.1).inducedStructureEquiv (L := L)).symm.toElementaryEmbedding.comp
    (f.comp ((equivShrink (k i).1.1).inducedStructureEquiv (L := L)).toElementaryEmbedding)

/-- `NoAronszajn.IsVopenka` is the textbook notion. -/
theorem isVopenka_iff_textbook (T : Cardinal.{u}) : IsVopenka T ↔ TextbookVopenka T :=
  ⟨textbook_of_isVopenka, isVopenka_of_textbook⟩

end NoAronszajnTests
