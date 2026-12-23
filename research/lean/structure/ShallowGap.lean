import ShallowGrid

/-!
# Uniform high-density examples separating the two trace hypotheses
-/
namespace Flagship.Containers.Routing.Traces.Rows
open Finset Function Fragments Shadow Flagship.Containers.Routing.Cross Cross.Dense Cross.Dense.Cells
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z P Q : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r s t n d : ℕ} {q p a b : ℝ}
variable {f : Row B V} {R : J → Row B V}


theorem compare (hs : 2 ≤ s) (hd : d+1 < s)
    (h : Exposed A ∨ Degenerate A d ∨ Sparse A d ∨ ChainOnEdges A) :
    Exposed A ∨ Depth A (s-2) := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (fun S hS => by have := h.sparse.depth S hS; omega)
  · exact .inr (fun S hS => by have := h.depth S hS; omega)
  · exact .inr (fun S hS => by have := (of_chain h).depth S hS; omega)

theorem prices (ht : 0 < t) (hm : 0 < m) (k : ℕ) :
    let q := 1/(m:ℝ)
    0 < q ∧ q ≤ 1 ∧ ((m^(2*t-1):ℕ):ℝ)*q^(2*t) = q ∧
      q^(2*t) ≤ ((m^(2*t*k):ℕ):ℝ)*(q^(2*t))^k := by
  intro q
  have hq : 0 < q := by unfold q; positivity
  have hu : q ≤ 1 := by
    unfold q
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hm
  have he : (m:ℝ)*q = 1 := mul_one_div_cancel (by positivity)
  refine ⟨hq,hu,?_,?_⟩
  · rw [Nat.cast_pow,show q^(2*t) = q^(2*t-1)*q by
      rw [←pow_succ,Nat.sub_add_cancel (by omega)],←mul_assoc,←mul_pow,he,one_pow,one_mul]
  · rw [Nat.cast_pow,←pow_mul,←mul_pow,he,one_pow]
    exact pow_le_one₀ hq.le hu

theorem gap (ht : 0 < t) (hk : 3 ≤ k) (hm : 0 < m) :
    let q := 1/(m:ℝ)
    let s := 2*t
    let W := (univ : Finset (Ground k m t))
    W.Nonempty ∧ ∃ A : Graph (Ground k m t),
      (∀ E ∈ A, E.card = s*k) ∧ Laminar A ∧ Heavy q (q*W.card/(2*s)) A ∧
      (∀ Z ⊆ A, ∀ d : ℕ, d+1 < s →
        Exposed Z ∨ Degenerate Z d ∨ Sparse Z d ∨ ChainOnEdges Z →
        ∀ b : ℝ, 0 ≤ b → ∃ C, Covers C Z ∧ s*(k:ℝ)*bill (b*q) C ≤ b^s*q*W.card) ∧
      (∀ p : ℝ, 4*q ≤ p → p ≤ 1 → coin W p (okay A) ≤ Real.exp (-(p*W.card/(8*s)))) ∧
      Maps A W q (1/(8*s)) 16 := by
  intro q s W
  have hs : 2 ≤ s := by unfold s; omega
  have hsp : 0 < s := by omega
  obtain ⟨hq,hu,hL,hl⟩ := prices ht hm k
  obtain ⟨hn,H,hH⟩ := boards (by omega : 2 ≤ k) (m^(2*t*k))
  have : Nonempty (Alphabet k m t) := ⟨⟨0,hn⟩⟩
  have : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  let A := allRows (table k m t) H
  have hr := grid k m t
  have hw : ∀ E ∈ A, E.card = s*k := fun _ h => hr.uniform (fun G hg => (hH.1.2 G hg).2) h
  have hla : Laminar A := (hr.pattern hH.1.1).laminar
  have hc : Heavy q (q*W.card/(2*s)) A := by
    rw [show W.card = Fintype.card (Ground k m t) from card_univ]
    exact hr.floor (by omega) hH hq hu hL hl
  have hmi := hla.sub (trim_subset A)
  refine ⟨univ_nonempty,A,hw,hla,hc,?_,?_,?_⟩
  · intro Z hz d hd hx b hb
    rw [show W.card = Fintype.card (Ground k m t) from card_univ]
    exact hr.small hs hk hH.1 hz (compare hs hd hx) hq hL hb
  · intro p hp hp'
    have hb : Based A W := fun E he =>
      ⟨card_pos.mp (by rw [hw E he];exact Nat.mul_pos hsp (by omega)),subset_univ _⟩
    have h := hmi.avoidance hb hq hp hp' hc
    have hq' : 0 < q := hq
    rwa [show p*(q*W.card/(2*s))/(4*q) = p*W.card/(8*s) by field_simp;ring] at h
  · refine hmi.fingerprints hq (by positivity) ?_ W
    rw [div_lt_iff₀ (by positivity)]
    linarith [show (2:ℝ) ≤ s by exact_mod_cast hs]

end
end Flagship.Containers.Routing.Traces.Rows
