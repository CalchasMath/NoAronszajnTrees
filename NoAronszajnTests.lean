module

public import NoAronszajnTests.Cardinals
public import NoAronszajnTests.FirstOrder
public import NoAronszajnTests.InsideModels
public import NoAronszajnTests.NotVacuous
public import NoAronszajnTests.SetsAsModel
public import NoAronszajnTests.SingularExample
public import NoAronszajnTests.Trees
public import NoAronszajnTests.TreesInModels
public import NoAronszajnTests.Vopenka

/-!
# Theorems about the definitions of the statement

These files test whether the definitions in `NoAronszajn.Statement` say what they should. They use
nothing of the development, and the main theorem does not use them. The most important results are
`standard_model` in `NoAronszajnTests.Trees`, `isVopenka_iff_textbook` in
`NoAronszajnTests.Vopenka`, `never_vacuous` in `NoAronszajnTests.NotVacuous` and
`conclusion_first_order` in `NoAronszajnTests.FirstOrder`.
-/
