import Mathlib

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [Fintype C]

noncomputable def WildNumberGreedyGap.kappa (H : SimpleGraph V) : ℕ :=
  Nat.card H.ConnectedComponent

noncomputable def WildNumberGreedyGap.edges (G : SimpleGraph V) : Finset (Sym2 V) :=
  (Set.toFinite G.edgeSet).toFinset

def WildNumberGreedyGap.colorEdges (G : SimpleGraph V) (γ : G.edgeSet → C)
    (c : C) : Set (Sym2 V) :=
  {e | ∃ h : e ∈ G.edgeSet, γ ⟨e, h⟩ = c}

def WildNumberGreedyGap.wildColorGraph (G : SimpleGraph V) (γ : G.edgeSet → C)
    (W : Finset (Sym2 V)) (c : C) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((W : Set (Sym2 V)) ∪ WildNumberGreedyGap.colorEdges G γ c)

def WildNumberGreedyGap.IsColorConnecting (G : SimpleGraph V) (γ : G.edgeSet → C)
    (W : Finset (Sym2 V)) : Prop :=
  (W : Set (Sym2 V)) ⊆ G.edgeSet ∧
    ∀ c, (WildNumberGreedyGap.wildColorGraph G γ W c).Connected

noncomputable def WildNumberGreedyGap.wildNumber (G : SimpleGraph V)
    (γ : G.edgeSet → C) : ℕ :=
  sInf {k | ∃ W : Finset (Sym2 V), WildNumberGreedyGap.IsColorConnecting G γ W ∧ W.card = k}

noncomputable def WildNumberGreedyGap.dip (G : SimpleGraph V) (γ : G.edgeSet → C)
    (W : Finset (Sym2 V)) (e : Sym2 V) : ℕ :=
  ∑ c : C, (WildNumberGreedyGap.kappa (WildNumberGreedyGap.wildColorGraph G γ W c) -
    WildNumberGreedyGap.kappa (WildNumberGreedyGap.wildColorGraph G γ (insert e W) c))

/-- The dip values after inserting the candidate, counted once for each original edge. -/
noncomputable def WildNumberGreedyGap.potential (G : SimpleGraph V) (γ : G.edgeSet → C)
    (W : Finset (Sym2 V)) (e : Sym2 V) : List ℕ :=
  ((WildNumberGreedyGap.edges G).val.map (WildNumberGreedyGap.dip G γ (insert e W))).sort (· ≥ ·)

/-- Prioritize the largest dip, then the lexicographically largest potential. -/
def WildNumberGreedyGap.IsGreedyStep (G : SimpleGraph V) (γ : G.edgeSet → C)
    (W : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  ¬ WildNumberGreedyGap.IsColorConnecting G γ W ∧ e ∈ WildNumberGreedyGap.edges G \ W ∧
    (∀ f ∈ WildNumberGreedyGap.edges G \ W,
      WildNumberGreedyGap.dip G γ W f ≤ WildNumberGreedyGap.dip G γ W e) ∧
    ∀ f ∈ WildNumberGreedyGap.edges G \ W,
      WildNumberGreedyGap.dip G γ W f = WildNumberGreedyGap.dip G γ W e →
      ¬ List.Lex (· < ·) (WildNumberGreedyGap.potential G γ W e)
        (WildNumberGreedyGap.potential G γ W f)

inductive WildNumberGreedyGap.IsGreedyRun (G : SimpleGraph V) (γ : G.edgeSet → C) :
    Finset (Sym2 V) → Prop
  | empty : WildNumberGreedyGap.IsGreedyRun G γ ∅
  | step {W : Finset (Sym2 V)} {e : Sym2 V} :
      WildNumberGreedyGap.IsGreedyRun G γ W → WildNumberGreedyGap.IsGreedyStep G γ W e →
      WildNumberGreedyGap.IsGreedyRun G γ (insert e W)

def WildNumberGreedyGap.IsGreedyOutput (G : SimpleGraph V) (γ : G.edgeSet → C)
    (W : Finset (Sym2 V)) : Prop :=
  WildNumberGreedyGap.IsGreedyRun G γ W ∧ WildNumberGreedyGap.IsColorConnecting G γ W

/-- Question 7.5, in the precise four-color family formulation. -/
def wishpool_target_prop : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), ∃ γ : G.edgeSet → Fin 4,
    G.Connected ∧ Function.Surjective γ ∧ WildNumberGreedyGap.wildNumber G γ = 5 * r ∧
      (∃ W, WildNumberGreedyGap.IsGreedyOutput G γ W) ∧
      ∀ W, WildNumberGreedyGap.IsGreedyOutput G γ W → W.card = 6 * r
