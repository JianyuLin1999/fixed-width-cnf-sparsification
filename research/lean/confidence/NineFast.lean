import NineBits

/-!
# Evaluation by bit operations
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Nine
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}


variable {f : Fin 9 → Finset V} {P Q R₀ : Finset (Fin 9)} {i₀ j₀ : Fin 9}
def pop (s : ℕ) := ∑ i : Fin 9, if s.testBit i.val then 1 else (0:ℕ)

theorem pop_code (P : Set9) : pop (code P) = P.card := by
  rw [pop,sum_boole,show univ.filter (fun i : Fin 9 => (code P).testBit i.val = true) = P by
    ext i; simp [code_at]]
  simp

def atCode (s : ℕ) : Rule → ℤ
  | .budget k P => if code P &&& s = 0 then k else 0
  | .refund k i => if (2^i.val : ℕ) &&& s = 0 then -(k:ℤ) else 0
  | .link k P i => if code P &&& s = 0 ∧ (2^i.val : ℕ) &&& s ≠ 0 then -(k:ℤ) else 0

theorem code_single (i : Fin 9) : code {i} = 2^i.val := by simp [code,combine]

theorem atCode_eq (P : Set9) : atCode (code P) = Rule.val P := by
  funext a
  cases a <;> simp [atCode,Rule.val,←code_single,code_disjoint]

def accepts (A B : List Set9) (s : ℕ) :=
  pop s ≤ 4 ∧ (∀ R ∈ A, s = code R ∨ pop (s &&& code R) ≤ 2) ∧ s ∉ B.map code

instance (A B : List Set9) (s : ℕ) : Decidable (accepts A B s) := by
  unfold accepts
  infer_instance

theorem accepts_code {A B : List Set9} (h : fits A B P) : accepts A B (code P) := by
  rw [accepts,pop_code]
  refine ⟨h.1,?_,?_⟩
  · intro R hR
    rw [←code_inter,pop_code,code_inj.eq_iff]
    exact h.2.1 R hR
  rintro hh
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hh
  exact h.2.2 (code_inj he ▸ hx)

theorem via_codes {L : Rules} {A B : List Set9}
    (h : 0 < need L ∧ 4*need L ≤ give L)
    (hs : ∀ s : Fin 512, accepts A B s.val → 0 ≤ (L.map (atCode s.val)).sum) :
    Checks L A B := by
  refine ⟨h.1,h.2,fun P _ hp => ?_⟩
  have hz := hs ⟨code P,code_small P⟩ (accepts_code hp)
  simpa only [atCode_eq,rate] using hz

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine
