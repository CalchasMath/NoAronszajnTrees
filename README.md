# The tree property at every regular cardinal above $\omega_1$

**Theorem.** *Suppose that $T$ is a Vopěnka cardinal. There is a countable transitive model
of ZFC in which every regular cardinal greater than $\omega_1$ has the tree property.*

A $\kappa$-tree is a tree of height $\kappa$ all of whose levels have cardinality less than $\kappa$.
It is Aronszajn if it has no cofinal branch. Thus the conclusion says that in one model there are no
$\kappa$-Aronszajn trees at any regular $\kappa\geq\aleph_2$. The lower bound is sharp, since ZFC proves
that there is an $\omega_1$-Aronszajn tree.

[The statements](Challenge.lean) · [With their proofs](Solution.lean) ·
[The main theorem](NoAronszajn/Conclusion/MainTheorem.lean#L150) · [Mathematical account](docs/GUIDE.md) ·
[Chapters](docs/CHAPTERS.md) · [References and provenance](formalization.yaml)

## The problem

Foreman and Magidor asked whether the tree property can hold simultaneously at all regular cardinals
above $\omega_1$. For a bounded interval, [Cummings, Hayut, Magidor, Neeman, Sinapova and Unger,
Theorem 1.1](https://arxiv.org/abs/2505.08118) obtain the property at the regular cardinals in
$[\aleph_2,\aleph_{\omega^2+3}]$, with $\aleph_{\omega^2}$ a strong limit.

There is a difficulty peculiar to the present argument. Suppose that one has arranged the tree
property at the required cardinals below $T$. To take the sets of rank less than $T$ as a model of
ZFC one still has to control the cofinality of $T$. For example, a name for a short cofinal sequence
may depend on unboundedly many stages of an iteration.

The proof uses the completions of initial segments of an iteration of length $T$ as bases. A condition
of the final forcing is itself a small complete Boolean algebra $E$ over such a base, with a specified
regular cardinal $a<T$. The requirements on trees through $a$ have been settled in $E$. An extension
adds no subsets of $a$ over $E$.

The point of this definition is the following fact. Given fewer than $T$ dense sets and a condition
$p$, there is a stronger condition $q$, of arbitrarily large length below $T$, which decides all of
them. For each dense set $D$ this means that densely many nonzero $y$ in the algebra of $q$ have the
property that the algebra restricted to $y$ extends some member of $D$. The choice of that member may
depend on $y$. Apply the fact to the dense sets deciding the entries of a name for a short sequence in
$T$. There are fewer than $T$ possible values in all, since the algebra is small. This is the
[preservation argument](docs/GUIDE.md#3-the-terminal-forcing).

To obtain the model in the ground universe we make two choices, in a particular order.
First choose names for the values of all closed Skolem terms. Mixing gives a single witness
for each existential formula with the parameters already chosen. This list is countable.
Now choose an ultrafilter so that membership on the classes of these names is well founded.
The [rank argument](NoAronszajn/BooleanModels/WellFoundedModel.lean) takes one dense set per name.
The Mostowski collapse gives the transitive model.

The supply of conditions comes from local lottery preparations, Mitchell forcings and the
Magidor–Shelah argument at successors of singular cardinals. The construction is assembled in
[Iteration and bridges](NoAronszajn/Conclusion/IterationAndBridges.lean) and
[The main theorem](NoAronszajn/Conclusion/MainTheorem.lean).

The folders in `NoAronszajn/` correspond to the parts of the development described in
[docs/CHAPTERS.md](docs/CHAPTERS.md).

## The formal statements

The theorem above is stated in [Challenge.lean](Challenge.lean) as follows.

```lean
theorem countableTransitiveModel {T : Cardinal.{u}} (h : NoAronszajn.IsVopenka T) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧
      NoAronszajn.ZFC (fun x y : A ↦ x.val ∈ y.val) ∧
      NoAronszajn.NoAronszajnTreesAboveOmega1 (fun x y : A ↦ x.val ∈ y.val)
```

Here `A` is a Mathlib set. Countability and transitivity are external, and the relation on
its elements is ordinary membership. The proof is
[`transitiveModel_of_vopenka`](NoAronszajn/Conclusion/MainTheorem.lean#L150). A second statement
only asks for a structure.

```lean
theorem noAronszajnTrees {T : Cardinal.{u}} (h : NoAronszajn.IsVopenka T) :
    ∃ (M : Type) (E : M → M → Prop),
      NoAronszajn.ZFC E ∧ NoAronszajn.NoAronszajnTreesAboveOmega1 E
```

* $T$ is inaccessible. For each first-order language of size less than $T$ and each family of
  $T$ structures of size less than $T$ in that language, there are distinct indices $i,j$ and an
  elementary embedding of the $i$th structure into the $j$th.
* $E$ interprets membership on $M$. Separation and Replacement range over all formulas with
  parameters. The axiom of choice is included.
* The first uncountable ordinal, the regular cardinals, the trees, the levels and the branches
  are computed in $(M,E)$. The bound on the size of a level may depend on the level. The
  ordering of a tree is strict, and the predecessors of each node are well-ordered.
  The relation is read on the node set. Any other pairs in its code are immaterial.
* The second statement only requires a carrier in `Type 0`. Both conclusions follow from
  [`wellFoundedModel_of_vopenka`](NoAronszajn/Conclusion/MainTheorem.lean#L130). The model's
  $\omega_1$ is countable from the outside.

**Consistency.** In an interpretation of the ambient type theory in which the hypothesis is realized,
the resulting structure witnesses the consistency of the indicated first-order theory by soundness.
Lean proves the two model-existence implications above. An interpretation of Lean in a
specified background theory, a bound on the inaccessible cardinals needed for such an interpretation
and optimality of the large cardinal hypothesis are outside its scope.

## Checking the definitions

[Challenge.lean](Challenge.lean) imports three Mathlib modules. It contains the two statements, and
their proofs are the only uses of `sorry` in the project. [Solution.lean](Solution.lean) imports the
[definitions used in the proof](NoAronszajn/Statement.lean) and applies
`TreeProperty.transitiveModel_of_vopenka` and `TreeProperty.noAronszajnTrees_of_vopenka`. The proof
is independent of the challenge and of the following tests.

| Question | Test theorem |
| --- | --- |
| Does an indexed family give the usual Vopěnka hypothesis? | [`isVopenka_iff_textbook`](NoAronszajnTests/Vopenka.lean) |
| What does the conclusion say in Mathlib's universe of sets? | [`standard_model`](NoAronszajnTests/Trees.lean) |
| Is the conclusion first-order? | [`conclusion_first_order`](NoAronszajnTests/FirstOrder.lean) |
| Does every model of ZFC have a regular cardinal above its $\omega_1$? | [`never_vacuous`](NoAronszajnTests/NotVacuous.lean) |
| In any such model, is a chain of size at least $\kappa$ enough? | [`branch_iff_chain`](NoAronszajnTests/TreesInModels.lean) |

## Reproducing the checks

Use Git and [elan](https://github.com/leanprover/elan) in the directory containing
[lakefile.toml](lakefile.toml). This project selects Lean 4.37.0 and pins its dependencies in
[lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
lake build
lake test
python3 scripts/check-lean-sources.py
```

On Linux with Python 3 and a working bubblewrap sandbox, run `./scripts/verify-comparator.sh`.
The [configuration](comparator.json) selects both statements and permits only `propext`,
`Classical.choice` and `Quot.sound`. To inspect the conclusions, run
`lake env lean` on a file containing the following commands.

```lean
import Solution
import NoAronszajn.Conclusion.MainTheorem
#check @countableTransitiveModel
#print axioms countableTransitiveModel
#print axioms TreeProperty.wellFoundedModel_of_vopenka
#print axioms noAronszajnTrees
```

Run `ruby scripts/validate-formalization.rb` to check the submission metadata, including the
lists of human authors and responsible maintainers.

## Sources and review

The proof builds on Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti). The methods of
Mitchell, Cummings–Foreman and Magidor–Shelah enter in the form described in the
[mathematical account](docs/GUIDE.md). All mathematical lemmas used in the proof are proved here or
in the pinned dependencies. The [metadata](formalization.yaml) give the sources and their roles,
related formalizations and the account of automation. This development presents the result as an
original proof. Priority is unknown.

Calchas is the pen name of the human who set the problem and guided the work over hundreds
of interactions. Drawing on their review of the existing literature, Calchas pressed for a
proof that the tree property could hold at every regular cardinal above $\omega_1$ in a single
model and directed successive rounds of simplification, formalization and review.

AI systems carried out most of the mathematical development, Lean formalization and writing.
Separate AI instances examined the statements and proofs. No complete human reading or
independent specialist review has been reported.

The project is licensed under the [Apache License 2.0](LICENSE). The workflow and validation scripts
derive from the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate) under the same license.
