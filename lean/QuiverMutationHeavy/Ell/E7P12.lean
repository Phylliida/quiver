import QuiverMutationHeavy.Ell.E7T

/-! Certificate checks, type `E7^(1,1)`, representatives 300–324 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e7Ct_300 : Fin 9 → Mat 9 := ![e7C_287, e7C_238, e7C_459, e7C_403, e7C_303, e7C_322, e7C_460, e7C_458, e7C_165]
def e7Kt_300 : Fin 9 → Fin 9 → ℕ := ![e7K_287, e7K_238, e7K_459, e7K_403, e7K_303, e7K_322, e7K_460, e7K_458, e7K_165]
theorem e7ok_300 : CheckData e7C_300 e7K_300 e7P_300 e7G_300 e7Ct_300 e7Kt_300 e7Q_300 e7H_300 := by
  decide +kernel
theorem e7ca_300 : e7cert.CheckAt ⟨300, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_300
def e7Ct_301 : Fin 9 → Mat 9 := ![e7C_169, e7C_220, e7C_381, e7C_169, e7C_380, e7C_306, e7C_275, e7C_166, e7C_306]
def e7Kt_301 : Fin 9 → Fin 9 → ℕ := ![e7K_169, e7K_220, e7K_381, e7K_169, e7K_380, e7K_306, e7K_275, e7K_166, e7K_306]
theorem e7ok_301 : CheckData e7C_301 e7K_301 e7P_301 e7G_301 e7Ct_301 e7Kt_301 e7Q_301 e7H_301 := by
  decide +kernel
theorem e7ca_301 : e7cert.CheckAt ⟨301, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_301
def e7Ct_302 : Fin 9 → Mat 9 := ![e7C_170, e7C_172, e7C_461, e7C_171, e7C_462, e7C_262, e7C_261, e7C_313, e7C_166]
def e7Kt_302 : Fin 9 → Fin 9 → ℕ := ![e7K_170, e7K_172, e7K_461, e7K_171, e7K_462, e7K_262, e7K_261, e7K_313, e7K_166]
theorem e7ok_302 : CheckData e7C_302 e7K_302 e7P_302 e7G_302 e7Ct_302 e7Kt_302 e7Q_302 e7H_302 := by
  decide +kernel
theorem e7ca_302 : e7cert.CheckAt ⟨302, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_302
def e7Ct_303 : Fin 9 → Mat 9 := ![e7C_310, e7C_239, e7C_361, e7C_252, e7C_168, e7C_189, e7C_415, e7C_419, e7C_300]
def e7Kt_303 : Fin 9 → Fin 9 → ℕ := ![e7K_310, e7K_239, e7K_361, e7K_252, e7K_168, e7K_189, e7K_415, e7K_419, e7K_300]
theorem e7ok_303 : CheckData e7C_303 e7K_303 e7P_303 e7G_303 e7Ct_303 e7Kt_303 e7Q_303 e7H_303 := by
  decide +kernel
theorem e7ca_303 : e7cert.CheckAt ⟨303, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_303
def e7Ct_304 : Fin 9 → Mat 9 := ![e7C_461, e7C_391, e7C_170, e7C_280, e7C_432, e7C_279, e7C_384, e7C_463, e7C_277]
def e7Kt_304 : Fin 9 → Fin 9 → ℕ := ![e7K_461, e7K_391, e7K_170, e7K_280, e7K_432, e7K_279, e7K_384, e7K_463, e7K_277]
theorem e7ok_304 : CheckData e7C_304 e7K_304 e7P_304 e7G_304 e7Ct_304 e7Kt_304 e7Q_304 e7H_304 := by
  decide +kernel
theorem e7ca_304 : e7cert.CheckAt ⟨304, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_304
def e7Ct_305 : Fin 9 → Mat 9 := ![e7C_438, e7C_232, e7C_432, e7C_454, e7C_170, e7C_314, e7C_453, e7C_421, e7C_289]
def e7Kt_305 : Fin 9 → Fin 9 → ℕ := ![e7K_438, e7K_232, e7K_432, e7K_454, e7K_170, e7K_314, e7K_453, e7K_421, e7K_289]
theorem e7ok_305 : CheckData e7C_305 e7K_305 e7P_305 e7G_305 e7Ct_305 e7Kt_305 e7Q_305 e7H_305 := by
  decide +kernel
theorem e7ca_305 : e7cert.CheckAt ⟨305, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_305
def e7Ct_306 : Fin 9 → Mat 9 := ![e7C_313, e7C_231, e7C_463, e7C_301, e7C_421, e7C_259, e7C_313, e7C_170, e7C_301]
def e7Kt_306 : Fin 9 → Fin 9 → ℕ := ![e7K_313, e7K_231, e7K_463, e7K_301, e7K_421, e7K_259, e7K_313, e7K_170, e7K_301]
theorem e7ok_306 : CheckData e7C_306 e7K_306 e7P_306 e7G_306 e7Ct_306 e7Kt_306 e7Q_306 e7H_306 := by
  decide +kernel
theorem e7ca_306 : e7cert.CheckAt ⟨306, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_306
def e7Ct_307 : Fin 9 → Mat 9 := ![e7C_464, e7C_173, e7C_462, e7C_413, e7C_171, e7C_413, e7C_462, e7C_173, e7C_290]
def e7Kt_307 : Fin 9 → Fin 9 → ℕ := ![e7K_464, e7K_173, e7K_462, e7K_413, e7K_171, e7K_413, e7K_462, e7K_173, e7K_290]
theorem e7ok_307 : CheckData e7C_307 e7K_307 e7P_307 e7G_307 e7Ct_307 e7Kt_307 e7Q_307 e7H_307 := by
  decide +kernel
theorem e7ca_307 : e7cert.CheckAt ⟨307, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_307
def e7Ct_308 : Fin 9 → Mat 9 := ![e7C_465, e7C_399, e7C_173, e7C_466, e7C_172, e7C_387, e7C_467, e7C_462, e7C_383]
def e7Kt_308 : Fin 9 → Fin 9 → ℕ := ![e7K_465, e7K_399, e7K_173, e7K_466, e7K_172, e7K_387, e7K_467, e7K_462, e7K_383]
theorem e7ok_308 : CheckData e7C_308 e7K_308 e7P_308 e7G_308 e7Ct_308 e7Kt_308 e7Q_308 e7H_308 := by
  decide +kernel
theorem e7ca_308 : e7cert.CheckAt ⟨308, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_308
def e7Ct_309 : Fin 9 → Mat 9 := ![e7C_280, e7C_400, e7C_174, e7C_436, e7C_467, e7C_233, e7C_172, e7C_468, e7C_384]
def e7Kt_309 : Fin 9 → Fin 9 → ℕ := ![e7K_280, e7K_400, e7K_174, e7K_436, e7K_467, e7K_233, e7K_172, e7K_468, e7K_384]
theorem e7ok_309 : CheckData e7C_309 e7K_309 e7P_309 e7G_309 e7Ct_309 e7Kt_309 e7Q_309 e7H_309 := by
  decide +kernel
theorem e7ca_309 : e7cert.CheckAt ⟨309, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_309
def e7Ct_310 : Fin 9 → Mat 9 := ![e7C_173, e7C_243, e7C_465, e7C_403, e7C_303, e7C_322, e7C_469, e7C_464, e7C_291]
def e7Kt_310 : Fin 9 → Fin 9 → ℕ := ![e7K_173, e7K_243, e7K_465, e7K_403, e7K_303, e7K_322, e7K_469, e7K_464, e7K_291]
theorem e7ok_310 : CheckData e7C_310 e7K_310 e7P_310 e7G_310 e7Ct_310 e7Kt_310 e7Q_310 e7H_310 := by
  decide +kernel
theorem e7ca_310 : e7cert.CheckAt ⟨310, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_310
def e7Ct_311 : Fin 9 → Mat 9 := ![e7C_403, e7C_215, e7C_466, e7C_173, e7C_184, e7C_287, e7C_470, e7C_413, e7C_177]
def e7Kt_311 : Fin 9 → Fin 9 → ℕ := ![e7K_403, e7K_215, e7K_466, e7K_173, e7K_184, e7K_287, e7K_470, e7K_413, e7K_177]
theorem e7ok_311 : CheckData e7C_311 e7K_311 e7P_311 e7G_311 e7Ct_311 e7Kt_311 e7Q_311 e7H_311 := by
  decide +kernel
theorem e7ca_311 : e7cert.CheckAt ⟨311, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_311
def e7Ct_312 : Fin 9 → Mat 9 := ![e7C_469, e7C_241, e7C_467, e7C_471, e7C_174, e7C_412, e7C_173, e7C_440, e7C_453]
def e7Kt_312 : Fin 9 → Fin 9 → ℕ := ![e7K_469, e7K_241, e7K_467, e7K_471, e7K_174, e7K_412, e7K_173, e7K_440, e7K_453]
theorem e7ok_312 : CheckData e7C_312 e7K_312 e7P_312 e7G_312 e7Ct_312 e7Kt_312 e7Q_312 e7H_312 := by
  decide +kernel
theorem e7ca_312 : e7cert.CheckAt ⟨312, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_312
def e7Ct_313 : Fin 9 → Mat 9 := ![e7C_260, e7C_240, e7C_468, e7C_306, e7C_440, e7C_260, e7C_302, e7C_174, e7C_306]
def e7Kt_313 : Fin 9 → Fin 9 → ℕ := ![e7K_260, e7K_240, e7K_468, e7K_306, e7K_440, e7K_260, e7K_302, e7K_174, e7K_306]
theorem e7ok_313 : CheckData e7C_313 e7K_313 e7P_313 e7G_313 e7Ct_313 e7Kt_313 e7Q_313 e7H_313 := by
  decide +kernel
theorem e7ca_313 : e7cert.CheckAt ⟨313, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_313
def e7Ct_314 : Fin 9 → Mat 9 := ![e7C_294, e7C_203, e7C_437, e7C_296, e7C_175, e7C_416, e7C_420, e7C_305, e7C_417]
def e7Kt_314 : Fin 9 → Fin 9 → ℕ := ![e7K_294, e7K_203, e7K_437, e7K_296, e7K_175, e7K_416, e7K_420, e7K_305, e7K_417]
theorem e7ok_314 : CheckData e7C_314 e7K_314 e7P_314 e7G_314 e7Ct_314 e7Kt_314 e7Q_314 e7H_314 := by
  decide +kernel
theorem e7ca_314 : e7cert.CheckAt ⟨314, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_314
def e7Ct_315 : Fin 9 → Mat 9 := ![e7C_363, e7C_392, e7C_177, e7C_244, e7C_457, e7C_292, e7C_451, e7C_441, e7C_398]
def e7Kt_315 : Fin 9 → Fin 9 → ℕ := ![e7K_363, e7K_392, e7K_177, e7K_244, e7K_457, e7K_292, e7K_451, e7K_441, e7K_398]
theorem e7ok_315 : CheckData e7C_315 e7K_315 e7P_315 e7G_315 e7Ct_315 e7Kt_315 e7Q_315 e7H_315 := by
  decide +kernel
theorem e7ca_315 : e7cert.CheckAt ⟨315, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_315
def e7Ct_316 : Fin 9 → Mat 9 := ![e7C_285, e7C_222, e7C_451, e7C_178, e7C_430, e7C_452, e7C_177, e7C_472, e7C_448]
def e7Kt_316 : Fin 9 → Fin 9 → ℕ := ![e7K_285, e7K_222, e7K_451, e7K_178, e7K_430, e7K_452, e7K_177, e7K_472, e7K_448]
theorem e7ok_316 : CheckData e7C_316 e7K_316 e7P_316 e7G_316 e7Ct_316 e7Kt_316 e7Q_316 e7H_316 := by
  decide +kernel
theorem e7ca_316 : e7cert.CheckAt ⟨316, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_316
def e7Ct_317 : Fin 9 → Mat 9 := ![e7C_179, e7C_218, e7C_404, e7C_472, e7C_179, e7C_319, e7C_266, e7C_178, e7C_319]
def e7Kt_317 : Fin 9 → Fin 9 → ℕ := ![e7K_179, e7K_218, e7K_404, e7K_472, e7K_179, e7K_319, e7K_266, e7K_178, e7K_319]
theorem e7ok_317 : CheckData e7C_317 e7K_317 e7P_317 e7G_317 e7Ct_317 e7Kt_317 e7Q_317 e7H_317 := by
  decide +kernel
theorem e7ca_317 : e7cert.CheckAt ⟨317, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_317
def e7Ct_318 : Fin 9 → Mat 9 := ![e7C_444, e7C_227, e7C_427, e7C_180, e7C_454, e7C_320, e7C_452, e7C_473, e7C_289]
def e7Kt_318 : Fin 9 → Fin 9 → ℕ := ![e7K_444, e7K_227, e7K_427, e7K_180, e7K_454, e7K_320, e7K_452, e7K_473, e7K_289]
theorem e7ok_318 : CheckData e7C_318 e7K_318 e7P_318 e7G_318 e7Ct_318 e7Kt_318 e7Q_318 e7H_318 := by
  decide +kernel
theorem e7ca_318 : e7cert.CheckAt ⟨318, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_318
def e7Ct_319 : Fin 9 → Mat 9 := ![e7C_317, e7C_226, e7C_407, e7C_473, e7C_317, e7C_180, e7C_317, e7C_180, e7C_317]
def e7Kt_319 : Fin 9 → Fin 9 → ℕ := ![e7K_317, e7K_226, e7K_407, e7K_473, e7K_317, e7K_180, e7K_317, e7K_180, e7K_317]
theorem e7ok_319 : CheckData e7C_319 e7K_319 e7P_319 e7G_319 e7Ct_319 e7Kt_319 e7Q_319 e7H_319 := by
  decide +kernel
theorem e7ca_319 : e7cert.CheckAt ⟨319, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_319
def e7Ct_320 : Fin 9 → Mat 9 := ![e7C_294, e7C_196, e7C_474, e7C_181, e7C_296, e7C_296, e7C_318, e7C_318, e7C_294]
def e7Kt_320 : Fin 9 → Fin 9 → ℕ := ![e7K_294, e7K_196, e7K_474, e7K_181, e7K_296, e7K_296, e7K_318, e7K_318, e7K_294]
theorem e7ok_320 : CheckData e7C_320 e7K_320 e7P_320 e7G_320 e7Ct_320 e7Kt_320 e7Q_320 e7H_320 := by
  decide +kernel
theorem e7ca_320 : e7cert.CheckAt ⟨320, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_320
def e7Ct_321 : Fin 9 → Mat 9 := ![e7C_401, e7C_366, e7C_184, e7C_239, e7C_183, e7C_466, e7C_429, e7C_415, e7C_249]
def e7Kt_321 : Fin 9 → Fin 9 → ℕ := ![e7K_401, e7K_366, e7K_184, e7K_239, e7K_183, e7K_466, e7K_429, e7K_415, e7K_249]
theorem e7ok_321 : CheckData e7C_321 e7K_321 e7P_321 e7G_321 e7Ct_321 e7Kt_321 e7Q_321 e7H_321 := by
  decide +kernel
theorem e7ca_321 : e7cert.CheckAt ⟨321, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_321
def e7Ct_322 : Fin 9 → Mat 9 := ![e7C_254, e7C_356, e7C_244, e7C_185, e7C_310, e7C_253, e7C_475, e7C_443, e7C_300]
def e7Kt_322 : Fin 9 → Fin 9 → ℕ := ![e7K_254, e7K_356, e7K_244, e7K_185, e7K_310, e7K_253, e7K_475, e7K_443, e7K_300]
theorem e7ok_322 : CheckData e7C_322 e7K_322 e7P_322 e7G_322 e7Ct_322 e7Kt_322 e7Q_322 e7H_322 := by
  decide +kernel
theorem e7ca_322 : e7cert.CheckAt ⟨322, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_322
def e7Ct_323 : Fin 9 → Mat 9 := ![e7C_186, e7C_209, e7C_245, e7C_475, e7C_272, e7C_325, e7C_185, e7C_476, e7C_424]
def e7Kt_323 : Fin 9 → Fin 9 → ℕ := ![e7K_186, e7K_209, e7K_245, e7K_475, e7K_272, e7K_325, e7K_185, e7K_476, e7K_424]
theorem e7ok_323 : CheckData e7C_323 e7K_323 e7P_323 e7G_323 e7Ct_323 e7Kt_323 e7Q_323 e7H_323 := by
  decide +kernel
theorem e7ca_323 : e7cert.CheckAt ⟨323, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_323
def e7Ct_324 : Fin 9 → Mat 9 := ![e7C_476, e7C_210, e7C_247, e7C_414, e7C_190, e7C_327, e7C_272, e7C_186, e7C_476]
def e7Kt_324 : Fin 9 → Fin 9 → ℕ := ![e7K_476, e7K_210, e7K_247, e7K_414, e7K_190, e7K_327, e7K_272, e7K_186, e7K_476]
theorem e7ok_324 : CheckData e7C_324 e7K_324 e7P_324 e7G_324 e7Ct_324 e7Kt_324 e7Q_324 e7H_324 := by
  decide +kernel
theorem e7ca_324 : e7cert.CheckAt ⟨324, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_324

theorem e7chunk12 : ∀ (i : ℕ) (h : i < 506), 300 ≤ i → i < 325 → e7cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e7ca_300, e7ca_301, e7ca_302, e7ca_303, e7ca_304, e7ca_305, e7ca_306, e7ca_307, e7ca_308, e7ca_309, e7ca_310, e7ca_311, e7ca_312, e7ca_313, e7ca_314, e7ca_315, e7ca_316, e7ca_317, e7ca_318, e7ca_319, e7ca_320, e7ca_321, e7ca_322, e7ca_323, e7ca_324]

end QuiverMutation.COQ3
