import Mathlib

universe u v w
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {R : Type v} [CommRing R]
variable {l : Type*} [Fintype l] [DecidableEq l]

open Equiv Equiv.Perm Finset Function
namespace Matrix

def minor (A : Matrix m m R) (r : l → m) (c : l → m) : R :=
    det (A.submatrix r c)

def principalMinor (A : Matrix m m R) (r : l → m) : R :=
  minor A r r

noncomputable def principalFunction (k : ℕ) (h₁ : k <= ((Finset.univ).toList : List m).length)
  : Fin k → m := fun i =>
    ((Finset.univ).toList : List m).get ⟨i.1, by
                                              have h1 : i < k := i.2
                                              apply Nat.lt_of_lt_of_le h1 h₁⟩



noncomputable def leadingPrincipalMinor (A : Matrix m m R) (k : ℕ)
  (h₁ : k <= ((Finset.univ).toList : List m).length)
  : R :=
    principalMinor A (principalFunction k h₁)


theorem posdef_imply_pos_eigen (A : Matrix m m ℝ) (h : IsHermitian A) :
    A.PosDef ↔ ∀ i : m, IsHermitian.eigenvalues h i > 0
      := by
         constructor
         · intro h1 i
           have h2 := h.eigenvalues_mem_spectrum_real i
           sorry



end Matrix
