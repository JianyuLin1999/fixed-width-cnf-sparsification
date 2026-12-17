import WordUniform

/-!
# A linear price increase at exactly half rank
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable {l : ℕ}

/-- G consists of *all* conditionally suppressed tests up to half rank. -/
def Inflation [DecidableEq V] (H : Graph V) (m k : ℕ) (t s c q ε : ℝ) : Prop :=
  let G := rare H univ ∅ t c k
  let K := Fintype.card V / (k:ℝ)
  Based H univ ∧
  (∀ E ∈ H, E.card = 2*k) ∧
  (∀ A : Finset V, A.card ≤ k → Legal H A ∧ ∃ E ∈ H, A ⊆ E) ∧
  (∀ A ∈ G, A.card = k) ∧
  (∃ B, Covers B H ∧ bill q B = q*K) ∧ Heavy q (q*K) H ∧
  (t*K - Real.log (2*(m*k:ℕ)) ≤ D H univ t ∅ ∧ D H univ t ∅ ≤ t*K) ∧
  Heavy q ((1-ε)*q*Fintype.card V) G ∧
  (1-ε)*s*Fintype.card V ≤ D G univ s ∅

theorem linear [AddGroup J] [Nontrivial J]
    (hs : 0 < s) (hs' : s ≤ 1) (ht : 0 < t)
    (hc : 0 < c) (hc' : c ≤ 1/8) (hq : 0 < q) (he : 0 < ε) (he' : ε ≤ 1)
    (hm : threshold (Fintype.card J) s c ε ≤ (Fintype.card ι:ℝ))
    (hb : 4*Fintype.card (ι → J) ≤ l*t) (hl : 1 ≤ q*l) :
    Inflation (spread ι J l) (Fintype.card ι) (Fintype.card J) t s c q ε := by
  have hk : 2 ≤ Fintype.card J := Fintype.one_lt_card
  obtain ⟨hm₁,hm₂,hm₃⟩ := choose_size hk hs hs' he he' hc hc' hm
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h := fit hm₁ ht hb
  obtain ⟨e⟩ := (inferInstance : Nonempty (ι × J))
  have hsub := copies_in h hc (show c ≤ 1 by linarith) hm₂ (by linarith)
  have hδ : 0 < c^Fintype.card J / 4 := by positivity
  have hbig := pattern_cost h.hl hl hδ hm₃ (small_alpha hs hs' he he').2
  refine ⟨?_,fun _ hE => (in_spread.mp hE).1,fun _ => all_short h.hn h.hl,
    fun _ hA => half_rank h hc.le hc' hA,input_upper e h.hn h.hl q,
    input_lower h.hn h.hl hq.le hl,⟨?_,sheet_cost e t ht.le l⟩,
    subprice hq.le hsub hbig,?_⟩
  · intro E hE
    refine ⟨card_pos.mp ?_,subset_univ _⟩
    rw [(in_spread.mp hE).1]
    omega
  · simpa only [Fintype.card_prod] using debt_lower h
  · apply pay_prob cut_based hs hs' he he' (le_refl _)
    intro X hx
    exact max_copies h.hl hδ hm₃ (X:=X) (fun E he' => hx _ (hsub he'))

theorem example_half (hk : 2 ≤ k) (hs : 0 < s) (hs' : s ≤ 1) (ht : 0 < t)
    (hc : 0 < c) (hc' : c ≤ 1/8) (hq : 0 < q) (he : 0 < ε) (he' : ε ≤ 1)
    (hm : threshold k s c ε ≤ (m:ℝ)) (hb : 4*(k:ℝ)^m ≤ l*t) (hl : 1 ≤ q*l) :
    Inflation (spread (Fin m) (Fin k) l) m k t s c q ε := by
  let : NeZero k := ⟨by omega⟩
  let : k.AtLeastTwo := ⟨hk⟩
  have hh := linear (ι:=Fin m) (J:=Fin k) hs hs' ht hc hc' hq he he'
    (by simpa only [Fintype.card_fin] using hm)
    (by rw [@Fintype.card_fun (Fin m) (Fin k) (fun x y => Classical.propDecidable (x=y)) _ _,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]; exact hb) hl
  simp only [Fintype.card_fin] at hh
  convert hh using 1

end
end Flagship.Containers.Routing.Sprinkle.Words
