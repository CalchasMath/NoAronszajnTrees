module

public import NoAronszajn.BooleanModels.TheBooleanUniverse
public import NoAronszajn.ModelsOfZFC.SmallModels

/-!
# Choosing an ultrafilter after the witnesses

For a countable list of names we can avoid ill-foundedness. Given a positive condition and a
name, take a representative of least possible rank on some nonzero part of the condition. On
that part even further restriction cannot lower the rank. Do this once for each name. Any
ultrafilter extending the resulting sequence gives a well-founded relation on the list.

The list we need consists of the values of the closed Skolem terms. By the maximum principle
one name serves as a witness in every quotient in which a witness exists. This determines the
list before the ultrafilter is chosen. Its image in the chosen quotient is elementary.
-/

@[expose] public section

open Order NoAronszajn TauCeti.Forcing BName
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.BV

section
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

/-- An ultrafilter meeting countably many prescribed dense sets of nonzero elements. -/
theorem Ultra.meet_dense [Nontrivial B] {I : Type} [Countable I] [Nonempty I] (D : I → B → Prop)
    (dense : ∀ i b, b ≠ ⊥ → ∃ c, c ≠ ⊥ ∧ c ≤ b ∧ D i c) :
    ∃ U : Ultra B, ∀ i, ∃ c ∈ U, D i c := by
  obtain ⟨e, onto⟩ := exists_surjective_nat I
  choose next pos le hit using dense
  let p : ℕ → {b : B // b ≠ ⊥} :=
    Nat.rec ⟨⊤, top_ne_bot⟩ fun n b ↦ ⟨next (e n) b b.2, pos _ _ _⟩
  have ant : Antitone fun n ↦ (p n).1 :=
    antitone_nat_of_succ_le fun n ↦ le _ _ _
  obtain ⟨U, h⟩ := Ultra.of_antitone _ ant fun n ↦ (p n).2
  refine ⟨U, fun i ↦ ?_⟩
  obtain ⟨n, rfl⟩ := onto i
  exact ⟨_, h (n + 1), hit _ _ _⟩

/-- Below a suitable part of any condition, a name has a representative of least possible rank.
The point is that no further restriction can lower this rank. -/
def LeastAt (x : Names κ B) (q : B) : Prop :=
  ∃ z : Names κ B, q ≤ eqVal x.1 z.1 ∧
    ∀ y : Names κ B, y.1.rank < z.1.rank → q ⊓ eqVal x.1 y.1 = ⊥

theorem leastAt_dense (x : Names κ B) (p : B) (hp : p ≠ ⊥) :
    ∃ q, q ≠ ⊥ ∧ q ≤ p ∧ LeastAt x q := by
  let A := {y : Names κ B | p ⊓ eqVal x.1 y.1 ≠ ⊥}
  have a : A.Nonempty := ⟨x, by simpa [A, eqVal_self] using hp⟩
  have wf : WellFounded (fun y z : Names κ B ↦ y.1.rank < z.1.rank) :=
    WellFounded.onFun (f := fun y : Names κ B ↦ y.1.rank) wellFounded_lt
  let z := wf.min A a
  refine ⟨p ⊓ eqVal x.1 z.1, wf.min_mem A a, inf_le_left, z, inf_le_right, fun y h ↦ ?_⟩
  have bot : p ⊓ eqVal x.1 y.1 = ⊥ := by
    by_contra ne
    exact wf.not_lt_min A (show y ∈ A from ne) h
  exact bot_unique ((inf_le_inf_right _ inf_le_left).trans bot.le)

/-- The ranks of the chosen representatives strictly decrease on passing to a member. -/
theorem ranked_ultra [Nontrivial B] {I : Type} [Countable I] [Nonempty I] (f : I → Names κ B) :
    ∃ (U : Ultra B) (r : I → Ordinal.{u}), ∀ i j, Mem (obj U (f i)) (obj U (f j)) → r i < r j := by
  obtain ⟨U, H⟩ := Ultra.meet_dense (fun i ↦ LeastAt (f i)) fun i ↦ leastAt_dense _
  choose q hq z ez low using H
  refine ⟨U, fun i ↦ (z i).1.rank, fun i j m ↦ ?_⟩
  have e : obj U (f j) = obj U (z j) := obj_eq.mpr (U.up (ez j) (hq j))
  rw [e, obj_mem, memVal_def] at m
  -- A member is locally equal to a child of the representative chosen for j.
  by_contra! h
  have v := Ultra.inf_mem.mpr ⟨hq i, m⟩
  apply U.bot_notMem
  refine U.up ?_ v
  rw [inf_iSup_eq]
  exact iSup_le fun k ↦ (inf_le_inf_left _ inf_le_right).trans
    (low i (child (z j) k) ((rank_child_lt _ _).trans_le h)).le

end

variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}} [IsHeight κ B]

/-- One name witnesses an existential formula simultaneously in every quotient where it holds. -/
theorem witness {n : ℕ} (φ : Formula (n + 1)) (v : Fin n → Names κ B) :
    ∃ x : Names κ B, ∀ U : Ultra B,
      (∃ y, φ.Holds Mem (Fin.snoc (α := fun _ ↦ Model κ U) (fun i ↦ obj U (v i)) y)) →
      φ.Holds Mem (Fin.snoc (α := fun _ ↦ Model κ U) (fun i ↦ obj U (v i)) (obj U x)) := by
  refine exists_name (S := fun U y ↦ φ.Holds Mem
    (Fin.snoc (α := fun _ ↦ Model κ U) (fun i ↦ obj U (v i)) y)) fun x ↦ ?_
  convert HasValue.formula φ (Fin.snoc (α := fun _ ↦ Names κ B) v x) using 3 with U
  exact (Fin.comp_snoc _ _ _).symm

/-- Evaluate the closed Skolem terms before choosing the ultrafilter. -/
def term : SkolemTerm → Names κ B
  | .mk φ t => (witness φ fun i ↦ term (t i)).choose

/-- There is a countable elementary submodel of one of the quotients on which membership is
externally well founded. The quotient itself need not be well founded. -/
theorem wellFounded_submodel (κ : Cardinal.{u}) (B : Type u)
    [CompleteBooleanAlgebra B] [IsHeight κ B] [Nontrivial B] :
    ∃ (U : Ultra B) (N : Type) (f : N → Model κ U),
      Countable N ∧ WellFounded (fun x y ↦ Mem (f x) (f y)) ∧
      ∀ {n : ℕ} (φ : Formula n) (v : Fin n → N),
        φ.Holds (fun x y ↦ Mem (f x) (f y)) v ↔ φ.Holds Mem fun i ↦ f (v i) := by
  have _ : Nonempty SkolemTerm := ⟨.mk (.eq 0 0) Fin.elim0⟩
  obtain ⟨U, r, lt⟩ := ranked_ultra (term (κ := κ) (B := B))
  let g (t : SkolemTerm) : Model κ U := obj U (term t)
  let N := Quotient (Setoid.ker g)
  let f : N → Model κ U := Setoid.kerLift g
  have e (t : N) : g t.out = f t := congrArg f t.out_eq
  refine ⟨U, N, f, Quotient.mk_surjective.countable, ?_, elementary_of_witnesses f
    (Setoid.kerLift_injective _) (fun _ _ ↦ Iff.rfl) ?_⟩
  -- One representative per class suffices. We need no invariance assertion about the ranks.
  · refine Subrelation.wf ?_ (WellFounded.onFun (f := fun t : N ↦ r t.out) wellFounded_lt)
    intro x y h
    exact lt _ _ (show Mem (g x.out) (g y.out) from by rwa [e, e])
  · intro n φ v h
    refine ⟨Quotient.mk _ (.mk φ fun i ↦ (v i).out), ?_⟩
    have eq : (fun i ↦ f (v i)) = fun i ↦ g (v i).out := funext fun i ↦ (e _).symm
    rw [eq] at h ⊢
    exact (witness φ (fun i ↦ term (v i).out)).choose_spec U h

end TreeProperty.BV
