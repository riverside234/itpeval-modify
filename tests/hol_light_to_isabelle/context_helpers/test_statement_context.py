"""Check that a statement comes with the definitions, notation and assumptions behind it, and with nothing else."""

import re
import unittest

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import repo_path
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.extract_hol_light import extract_records as extract_babel
from eval.pipeline.hol_light_to_isabelle.context_helpers.afp_imports import AFP_THEORIES
from eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.extract_hol_light import extract_records as extract_hundred
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.common import DATASET_ROOT
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.extract_hol_light import extract_records as extract_most_match
from eval.sampled_evaluation.statement_context import free_names, outer_items, statement_context, without_comments

THEORY = r"""theory Scratch
  imports Main
begin

text \<open>HOL Light proves the goal with definition unused.\<close>
(* The proof in HOL Light: ARITH_TAC (* nested *) *)

definition unused :: "nat \<Rightarrow> nat" where "unused n = n"

datatype tree = Leaf | Node (left: tree) nat (right: tree)

fun size_of :: "tree \<Rightarrow> nat" where
  "size_of Leaf = 0"  \<comment> \<open>as in HOL Light\<close>
| "size_of (Node l x r) = size_of l + 1 + size_of r"

lemma size_of_mirror [simp]: "size_of (Node l x r) = size_of (Node r x l)"
  by (simp add: algebra_simps)

declare size_of.simps [simp del]

function half :: "nat \<Rightarrow> nat" where
  "half n = (if n < 2 then 0 else Suc (half (n - 2)))"
  by pat_completeness auto
termination by lexicographic_order

abbreviation twice (\<open>\<two>_\<close> [90] 90) where "\<two>n \<equiv> n + (n :: nat)"

locale magma =
  fixes op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"  (infixl "\<odot>" 70)
  assumes assoc: "(x \<odot> y) \<odot> z = x \<odot> (y \<odot> z)"
begin

definition square where "square x = x \<odot> x"

definition cube where "cube x = square x \<odot> x"

lemma square_square: "square (square x) = cube x \<odot> x"
  unfolding cube_def square_def by (simp add: assoc)

end

locale pointed = left: magma f + magma g for f g +
  fixes e
  assumes unit: "g e x = x"

consts witness :: "nat \<Rightarrow> nat"
specification (witness)
  witness_less: "witness n \<le> n"
  by (rule exI[of _ "\<lambda>n. 0"]) simp

instantiation tree :: times
begin

fun times_tree where "times_tree Leaf t = t" | "times_tree (Node l x r) t = Node l x (r * t)"

instance ..

end

interpretation half: magma "\<lambda>x y. x + (y :: nat)"
  by unfold_locales simp

bundle dots begin
notation half (\<open>\<dots>_\<close> [90] 90)
end

"""


def record(statement, prefix="", theory=THEORY):
    return {"isabelle_context_before_target": theory, "isabelle_statement": statement, "isabelle_proof_prefix": prefix}


def names(*args, **options):
    return [item["name"] for item in statement_context(record(*args, **options))[1]["selected_snippets"]]


class StatementContextTests(unittest.TestCase):
    def test_a_definition_brings_what_it_uses_but_no_lemma_proof_or_comment(self):
        text, info = statement_context(record('lemma goal: "half (size_of t) \\<le> size_of t"'))
        expected = r"""datatype tree = Leaf | Node (left: tree) nat (right: tree)

fun size_of :: "tree \<Rightarrow> nat" where
  "size_of Leaf = 0"
| "size_of (Node l x r) = size_of l + 1 + size_of r"

function half :: "nat \<Rightarrow> nat" where
  "half n = (if n < 2 then 0 else Suc (half (n - 2)))"
"""
        self.assertEqual(expected.rstrip(), text)
        self.assertEqual(["tree", "size_of", "half"], [item["name"] for item in info["selected_snippets"]])
        self.assertEqual(len(text), info["selected_chars"])
        text, info = statement_context(record('lemma goal: "(n :: nat) + 0 = n"'))
        self.assertEqual(("", 0, []), (text, info["selected_chars"], info["selected_snippets"]))

    def test_variables_and_foreign_names_bring_nothing(self):
        for statement in (
                'lemma goal: "\\<forall>half. half = (half :: nat)"',
                'lemma goal: "(\\<lambda>unused square. unused) = f"',
                'lemma goal: "{half | half. half < (2 :: nat)} = {0, 1}"',
                'lemma goal: "(let half = 1 in half) = (1 :: nat)"',
                'lemma goal: fixes half unused :: nat assumes "half = unused" shows "unused = half"',
                'lemma half: "n = (n :: nat)"',  # Its own name.
                'lemma goal: "square x = cube x"',  # They exist in the locale only.
                'lemma goal: "\\<dots>n = n"',  # The bundle is closed.
        ):
            with self.subTest(statement=statement):
                self.assertEqual([], names(statement))
        # The second value marks what may be a variable of a pattern.
        self.assertEqual([("half", False), ("n", False), ("Suc", False), ("k", True), ("k", True), ("n", False)], list(
            free_names(r"\<forall>m. half m = n \<and> (case m of Suc k \<Rightarrow> k = n)")))

    def test_notation_bundles_and_a_started_proof_count_as_words(self):
        self.assertEqual(["twice"], names('lemma goal: "\\<two>n = n + n"'))
        text, _ = statement_context(record('lemma goal: includes dots shows "\\<dots>n \\<le> n"'))
        self.assertIn('function half', text)
        self.assertIn("bundle dots\nbegin\n\nnotation half (\\<open>\\<dots>_\\<close> [90] 90)\n\nend", text)
        self.assertEqual(["half"], names('lemma goal: "f n = n"', "unfolding half_def"))

    def test_a_specification_and_an_instance_give_a_constant_its_meaning(self):
        text, _ = statement_context(record('lemma goal: "witness 0 = 0"'))
        self.assertEqual('consts witness :: "nat \\<Rightarrow> nat"\n\nspecification (witness)\n'
                         '  witness_less: "witness n \\<le> n"', text)
        text, _ = statement_context(record('lemma goal: "size_of (s * t) = size_of s + size_of t"'))
        self.assertTrue(text.endswith("end"))
        self.assertIn("instantiation tree :: times\nbegin\n\nfun times_tree where", text)
        self.assertNotIn("instance ..", text)

    def test_locales_bring_their_assumptions_parents_and_only_the_used_definitions(self):
        text, _ = statement_context(record('lemma (in magma) goal: "square x = x \\<odot> x"'))
        self.assertEqual(r"""locale magma =
  fixes op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"  (infixl "\<odot>" 70)
  assumes assoc: "(x \<odot> y) \<odot> z = x \<odot> (y \<odot> z)"
begin

definition square where "square x = x \<odot> x"

end""", text)
        # The theorem stands in an open context, so the block stays open. A prefix leads to the definitions of a parent.
        opened = THEORY + "context pointed\nbegin\n\n"
        text, _ = statement_context(record('lemma goal: "left.cube e = f (left.square e) e"', theory=opened))
        self.assertEqual(["magma", "square", "cube", "pointed"], names('lemma goal: "left.cube e = e"', theory=opened)[:4])
        self.assertIn('assumes unit: "g e x = x"', text)
        self.assertTrue(text.endswith("context pointed\nbegin"))
        self.assertNotIn("square_square", text)

    def test_an_interpretation_appears_only_for_a_name_with_its_prefix(self):
        self.assertEqual(["half"], names('lemma goal: "half n = n"'))
        self.assertEqual({"half", "magma", "square"}, set(names('lemma goal: "half.square n = n + n"')))
        text, _ = statement_context(record('lemma goal: "half.square n = n + n"'))
        self.assertIn('interpretation half: magma "\\<lambda>x y. x + (y :: nat)"', text)
        self.assertNotIn("function half", text)

    def test_nothing_after_the_theorem_or_from_the_other_fields_is_read(self):
        row = {**record('lemma goal: "later n = n"'), "hol_light_proof": "half", "hol_light_statement": "size_of",
               "isabelle_theory_template": THEORY + 'lemma goal: "later n = n"\ndefinition later where "later n = n"',
               "isabelle_prompt_context": "lemma known: True"}
        self.assertEqual("", statement_context(row)[0])

    def test_comments_and_long_symbols_do_not_confuse_the_reader(self):
        self.assertEqual('a "(* no comment *)" b', without_comments('a "(* no comment *)"(* one (* two *) *) b'))
        self.assertEqual('x \\<open>y \\<close>', without_comments('x \\<open>y \\<^cancel>\\<open>z\\<close>\\<close>'))
        self.assertEqual(["definition", r"primes_\<theta>", "where", "="],
                         [item.text for item in outer_items(r"definition primes_\<theta> where =")])


class DatasetContextTests(unittest.TestCase):
    """Real theorems of each dataset."""

    def contexts(self, extract, topic):
        found = {}
        for row in extract(topic=topic):
            text, info = found[row["target_key"]] = statement_context(row)
            plain = re.sub(r"\(\* from (?:\w+\.thy|the theory of the theorem) \*\)", "", text)
            words = {item.text for item in outer_items(plain) if item.kind == "name"}
            self.assertFalse(words & {"lemma", "theorem", "corollary", "proposition", "lemmas", "by", "proof", "apply",
                                      "sorry", "declare", "termination", "instance"}, row["target_key"])
            self.assertNotRegex(plain, r"\(\*|(?i:HOL.Light)|\\<comment>")
            self.assertEqual(len(text), info["selected_chars"])
        return found

    def test_babel_formal_theorems_get_their_locale(self):
        for text, _ in self.contexts(extract_babel, "lattice_like").values():
            self.assertRegex(text, r'\Alocale lattice_like =[^~]+sup_le_intro[^~]+\nbegin\Z')
        found = self.contexts(extract_babel, "inner_product")
        self.assertIn('definition subV', found["parallelogram"][0])
        self.assertGreater(sum('definition subV' not in text for text, _ in found.values()), 1)

    def test_hundred_theorems_get_their_definitions(self):
        found = self.contexts(extract_hundred, "030_the_ballot_problem")
        self.assertEqual(["vote", "all_countings"],
                         [item["name"] for item in found["all_countings"][1]["selected_snippets"]])
        # Notation, a prefix and an operation of a type class.
        found = self.contexts(extract_hundred, "089_the_factor_and_remainder_theorems")
        kinds = {item["kind"] for item in found["order"][1]["selected_snippets"]}
        self.assertLessEqual({"typedef", "syntax", "translations", "instantiation", "lift_definition"}, kinds)
        self.assertIn('definition "p * q =', found["order"][0])
        self.assertNotIn('definition "x < y', found["order"][0])

    @unittest.skipUnless(repo_path(DATASET_ROOT).is_dir(), "most-match dataset not installed")
    def test_most_match_gets_definitions_of_imported_theories(self):
        found = self.contexts(extract_most_match, "FSigma")
        text, info = found["closed_imp_fsigma_in"]
        self.assertLess(text.index("(* from Abstract_Topology.thy *)"), text.index("definition closedin"))
        self.assertLess(text.index("definition closedin"), text.index("(* from the theory of the theorem *)"))
        self.assertTrue(text.endswith('where "fsigma_in X \\<equiv> countable union_of closedin X"'))
        self.assertEqual({"", "Abstract_Topology.thy"},
                         {item["origin"].rpartition("/")[2] for item in info["selected_snippets"]})
        for text, _ in self.contexts(extract_most_match, "Cross3").values():
            self.assertNotIn("cross_triple", text)  # A lemma of the theory.

    def test_a_missing_archive_is_named(self):
        text, info = statement_context(record('lemma goal: "angle a b c = 0"', theory=(
            'theory Scratch imports "Triangle.No_Such_Theory" "HOL-Analysis.Analysis" begin\n')))
        self.assertEqual(("", ["Triangle.No_Such_Theory"]), (text, info["missing_theories"]))

    @unittest.skipUnless((repo_path(AFP_THEORIES) / "Triangle" / "Angles.thy").is_file(), "Triangle entry not installed")
    def test_definitions_come_from_the_archive_of_formal_proofs(self):
        text, info = self.contexts(extract_hundred, "065_isosceles_triangle_theorem")["isosceles_triangle"]
        self.assertTrue(text.startswith("(* from Angles.thy *)\n\ndefinition vangle where"))
        self.assertEqual(["vangle", "angle"], [item["name"] for item in info["selected_snippets"]])


if __name__ == "__main__":
    unittest.main()
