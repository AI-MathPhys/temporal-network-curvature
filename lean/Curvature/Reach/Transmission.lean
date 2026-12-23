import Curvature.Reach.TwoHop

/-!
# Applying the batch recurrence to an actual schedule

The two pre-batch events depend only on earlier contacts. Splitting on
the last transmission time gives the recurrence, including ties and
parallel events on a directed contact.
-/

namespace Curvature.TemporalGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (G : TemporalGraph V m)

noncomputable def priorContacts (i j : V) (t : ℝ) : Finset (Fin m) :=
  (G.contactsOn i j t).filter fun e => G.time e < t

noncomputable def tieBatch (j l : V) (t : ℝ) : Finset (Fin m) :=
  (G.contactsOn j l t).filter fun e => G.time e = t

def viaBefore (i j l : V) (t : ℝ) (ω : Fin m → Bool) : Prop :=
  ∃ a ∈ G.priorContacts i j t, ∃ b ∈ G.priorContacts j l t,
    G.time a < G.time b ∧ ω a = true ∧ ω b = true

/-- C.1 directly from the contact list. No pre-batch independence or
containment assumption is required as input. -/
theorem transmission_at_time (p : Fin m → ℝ) (i j l : V) (t : ℝ) :
    let before := bernProb p (G.viaBefore i j l t)
    let eligible := 1 - ∏ a ∈ G.priorContacts i j t, (1 - p a)
    let batch := 1 - ∏ b ∈ G.tieBatch j l t, (1 - p b)
    G.T2 p i j l t = (1 - batch) * before + batch * eligible := by
  let B := G.tieBatch j l t
  let E := G.viaBefore i j l t
  let F := fun ω : Fin m → Bool => ∃ a ∈ G.priorContacts i j t, ω a = true
  have old {x y : V} {e : Fin m} (he : e ∈ G.priorContacts x y t) : e ∈ Bᶜ :=
    mem_compl.mpr fun hb => (mem_filter.mp he).2.ne (mem_filter.mp hb).2
  have hE : DependsOn Bᶜ E := by
    intro w v hw
    constructor <;> rintro ⟨a,ha,b,hb,ht,h1,h2⟩
    · exact ⟨a,ha,b,hb,ht,(hw a (old ha)).symm.trans h1,(hw b (old hb)).symm.trans h2⟩
    · exact ⟨a,ha,b,hb,ht,(hw a (old ha)).trans h1,(hw b (old hb)).trans h2⟩
  have hF : DependsOn Bᶜ F := by
    intro w v hw
    constructor <;> rintro ⟨a,ha,h1⟩
    · exact ⟨a,ha,(hw a (old ha)).symm.trans h1⟩
    · exact ⟨a,ha,(hw a (old ha)).trans h1⟩
  have sub : ∀ ω, E ω → F ω := by
    rintro ω ⟨a,ha,_,_,_,h1,_⟩
    exact ⟨a,ha,h1⟩
  have split : ∀ ω, G.twoHopViaEvent i j l t ω ↔
      E ω ∨ (F ω ∧ ∃ b ∈ B, ω b = true) := by
    intro ω
    constructor
    · rintro ⟨a,ha,b,hb,ht,h1,h2⟩
      have hbt := (G.mem_contactsOn.mp hb).1
      have ha' : a ∈ G.priorContacts i j t := mem_filter.mpr ⟨ha,ht.trans_le hbt⟩
      rcases hbt.eq_or_lt with eq | lt
      · exact Or.inr ⟨⟨a,ha',h1⟩,b,mem_filter.mpr ⟨hb,eq⟩,h2⟩
      · exact Or.inl ⟨a,ha',b,mem_filter.mpr ⟨hb,lt⟩,ht,h1,h2⟩
    · rintro (⟨a,ha,b,hb,ht,h1,h2⟩ | ⟨⟨a,ha,h1⟩,b,hb,h2⟩)
      · exact ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,ht,h1,h2⟩
      · exact ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,
          lt_of_lt_of_eq (mem_filter.mp ha).2 (mem_filter.mp hb).2.symm,h1,h2⟩
  have direct : bernProb p F = 1 - ∏ a ∈ G.priorContacts i j t, (1 - p a) :=
    bernProb_exists_true_on p _
  unfold T2
  rw [bernProb_congr p split, batch_twohop_recurrence p B sub hE hF, direct]

end Curvature.TemporalGraph
