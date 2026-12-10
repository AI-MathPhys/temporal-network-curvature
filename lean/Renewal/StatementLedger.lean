import Mathlib

namespace Renewal

inductive FormalizationStatus
  | proved
  | conditionalInterface
  | computerCertified
  | statementEncoded
  | notStarted
  deriving Repr, DecidableEq

structure StatementRecord where
  latexLabel : String
  kind : String
  title : String
  sourceLine : Nat
  status : FormalizationStatus
  leanName : String
  deriving Repr

/-- Initial source map.  The generated JSON file contains all 215 labeled
statements; this executable list records the proof-complete V1 kernel. -/
def v1Records : List StatementRecord := [
  { latexLabel := "thm:sup-static-mean-preservation", kind := "theorem",
    title := "Static mean aggregate-hazard preservation", sourceLine := 334,
    status := .proved, leanName := "Renewal.static_mean_preservation" },
  { latexLabel := "lem:cavity-mean", kind := "lemma",
    title := "Corrected cavity-mean formula", sourceLine := 692,
    status := .proved, leanName := "Renewal.corrected_cavity_mean_formula" },
  { latexLabel := "thm:fk", kind := "theorem",
    title := "Exact cavity Feynman--Kac representation", sourceLine := 580,
    status := .proved, leanName := "Renewal.exact_cavity_survival_product" },
  { latexLabel := "thm:KS-rate", kind := "theorem",
    title := "Uniform distributional fidelity at rate $d_{eff}^{-1}$", sourceLine := 882,
    status := .proved, leanName := "Renewal.uniform_survival_fidelity" },
  { latexLabel := "thm:two-endpoint", kind := "theorem",
    title := "Two-endpoint freezing criterion", sourceLine := 5057,
    status := .proved, leanName := "Renewal.two_endpoint_criterion_iff" },
  { latexLabel := "thm:frozen-phase-memory", kind := "theorem",
    title := "Frozen directing phase and exact collective covariance", sourceLine := 7448,
    status := .conditionalInterface, leanName := "" },
  { latexLabel := "thm:global-K2-certified-bracket", kind := "theorem",
    title := "Global interval-certified K=2 barrier bracket", sourceLine := 11904,
    status := .computerCertified, leanName := "Renewal.Certificates.k2_barrier_bracket" }
]

end Renewal
