import QuiverMutationHeavy.Ell.E7T

/-! Certificate checks, type `E7^(1,1)`, representatives 250–274 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e7Ct_250 : Fin 9 → Mat 9 := ![e7C_132, e7C_326, e7C_181, e7C_408, e7C_132, e7C_132, e7C_248, e7C_248, e7C_132]
def e7Kt_250 : Fin 9 → Fin 9 → ℕ := ![e7K_132, e7K_326, e7K_181, e7K_408, e7K_132, e7K_132, e7K_248, e7K_248, e7K_132]
theorem e7ok_250 : CheckData e7C_250 e7K_250 e7P_250 e7G_250 e7Ct_250 e7Kt_250 e7Q_250 e7H_250 := by
  decide +kernel
theorem e7ca_250 : e7cert.CheckAt ⟨250, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_250
def e7Ct_251 : Fin 9 → Mat 9 := ![e7C_248, e7C_327, e7C_182, e7C_361, e7C_139, e7C_252, e7C_247, e7C_132, e7C_405]
def e7Kt_251 : Fin 9 → Fin 9 → ℕ := ![e7K_248, e7K_327, e7K_182, e7K_361, e7K_139, e7K_252, e7K_247, e7K_132, e7K_405]
theorem e7ok_251 : CheckData e7C_251 e7K_251 e7P_251 e7G_251 e7Ct_251 e7Kt_251 e7Q_251 e7H_251 := by
  decide +kernel
theorem e7ca_251 : e7cert.CheckAt ⟨251, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_251
def e7Ct_252 : Fin 9 → Mat 9 := ![e7C_246, e7C_258, e7C_142, e7C_303, e7C_137, e7C_133, e7C_135, e7C_251, e7C_246]
def e7Kt_252 : Fin 9 → Fin 9 → ℕ := ![e7K_246, e7K_258, e7K_142, e7K_303, e7K_137, e7K_133, e7K_135, e7K_251, e7K_246]
theorem e7ok_252 : CheckData e7C_252 e7K_252 e7P_252 e7G_252 e7Ct_252 e7Kt_252 e7Q_252 e7H_252 := by
  decide +kernel
theorem e7ca_252 : e7cert.CheckAt ⟨252, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_252
def e7Ct_253 : Fin 9 → Mat 9 := ![e7C_140, e7C_214, e7C_330, e7C_291, e7C_165, e7C_156, e7C_409, e7C_410, e7C_322]
def e7Kt_253 : Fin 9 → Fin 9 → ℕ := ![e7K_140, e7K_214, e7K_330, e7K_291, e7K_165, e7K_156, e7K_409, e7K_410, e7K_322]
theorem e7ok_253 : CheckData e7C_253 e7K_253 e7P_253 e7G_253 e7Ct_253 e7Kt_253 e7Q_253 e7H_253 := by
  decide +kernel
theorem e7ca_253 : e7cert.CheckAt ⟨253, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_253
def e7Ct_254 : Fin 9 → Mat 9 := ![e7C_287, e7C_215, e7C_411, e7C_140, e7C_173, e7C_156, e7C_412, e7C_413, e7C_322]
def e7Kt_254 : Fin 9 → Fin 9 → ℕ := ![e7K_287, e7K_215, e7K_411, e7K_140, e7K_173, e7K_156, e7K_412, e7K_413, e7K_322]
theorem e7ok_254 : CheckData e7C_254 e7K_254 e7P_254 e7G_254 e7Ct_254 e7Kt_254 e7Q_254 e7H_254 := by
  decide +kernel
theorem e7ca_254 : e7cert.CheckAt ⟨254, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_254
def e7Ct_255 : Fin 9 → Mat 9 := ![e7C_374, e7C_216, e7C_329, e7C_412, e7C_143, e7C_257, e7C_140, e7C_414, e7C_186]
def e7Kt_255 : Fin 9 → Fin 9 → ℕ := ![e7K_374, e7K_216, e7K_329, e7K_412, e7K_143, e7K_257, e7K_140, e7K_414, e7K_186]
theorem e7ok_255 : CheckData e7C_255 e7K_255 e7P_255 e7G_255 e7Ct_255 e7Kt_255 e7Q_255 e7H_255 := by
  decide +kernel
theorem e7ca_255 : e7cert.CheckAt ⟨255, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_255
def e7Ct_256 : Fin 9 → Mat 9 := ![e7C_410, e7C_184, e7C_295, e7C_413, e7C_144, e7C_142, e7C_415, e7C_140, e7C_164]
def e7Kt_256 : Fin 9 → Fin 9 → ℕ := ![e7K_410, e7K_184, e7K_295, e7K_413, e7K_144, e7K_142, e7K_415, e7K_140, e7K_164]
theorem e7ok_256 : CheckData e7C_256 e7K_256 e7P_256 e7G_256 e7Ct_256 e7Kt_256 e7Q_256 e7H_256 := by
  decide +kernel
theorem e7ca_256 : e7cert.CheckAt ⟨256, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_256
def e7Ct_257 : Fin 9 → Mat 9 := ![e7C_416, e7C_213, e7C_331, e7C_417, e7C_145, e7C_141, e7C_255, e7C_418, e7C_187]
def e7Kt_257 : Fin 9 → Fin 9 → ℕ := ![e7K_416, e7K_213, e7K_331, e7K_417, e7K_145, e7K_141, e7K_255, e7K_418, e7K_187]
theorem e7ok_257 : CheckData e7C_257 e7K_257 e7P_257 e7G_257 e7Ct_257 e7Kt_257 e7Q_257 e7H_257 := by
  decide +kernel
theorem e7ca_257 : e7cert.CheckAt ⟨257, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_257
def e7Ct_258 : Fin 9 → Mat 9 := ![e7C_284, e7C_189, e7C_327, e7C_284, e7C_146, e7C_419, e7C_252, e7C_141, e7C_188]
def e7Kt_258 : Fin 9 → Fin 9 → ℕ := ![e7K_284, e7K_189, e7K_327, e7K_284, e7K_146, e7K_419, e7K_252, e7K_141, e7K_188]
theorem e7ok_258 : CheckData e7C_258 e7K_258 e7P_258 e7G_258 e7Ct_258 e7Kt_258 e7Q_258 e7H_258 := by
  decide +kernel
theorem e7ca_258 : e7cert.CheckAt ⟨258, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_258
def e7Ct_259 : Fin 9 → Mat 9 := ![e7C_143, e7C_202, e7C_333, e7C_275, e7C_420, e7C_175, e7C_166, e7C_306, e7C_262]
def e7Kt_259 : Fin 9 → Fin 9 → ℕ := ![e7K_143, e7K_202, e7K_333, e7K_275, e7K_420, e7K_175, e7K_166, e7K_306, e7K_262]
theorem e7ok_259 : CheckData e7C_259 e7K_259 e7P_259 e7G_259 e7Ct_259 e7Kt_259 e7Q_259 e7H_259 := by
  decide +kernel
theorem e7ca_259 : e7cert.CheckAt ⟨259, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_259
def e7Ct_260 : Fin 9 → Mat 9 := ![e7C_313, e7C_217, e7C_332, e7C_313, e7C_414, e7C_262, e7C_261, e7C_143, e7C_190]
def e7Kt_260 : Fin 9 → Fin 9 → ℕ := ![e7K_313, e7K_217, e7K_332, e7K_313, e7K_414, e7K_262, e7K_261, e7K_143, e7K_190]
theorem e7ok_260 : CheckData e7C_260 e7K_260 e7P_260 e7G_260 e7Ct_260 e7Kt_260 e7Q_260 e7H_260 := by
  decide +kernel
theorem e7ca_260 : e7cert.CheckAt ⟨260, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_260
def e7Ct_261 : Fin 9 → Mat 9 := ![e7C_174, e7C_183, e7C_280, e7C_302, e7C_415, e7C_168, e7C_144, e7C_260, e7C_155]
def e7Kt_261 : Fin 9 → Fin 9 → ℕ := ![e7K_174, e7K_183, e7K_280, e7K_302, e7K_415, e7K_168, e7K_144, e7K_260, e7K_155]
theorem e7ok_261 : CheckData e7C_261 e7K_261 e7P_261 e7G_261 e7Ct_261 e7Kt_261 e7Q_261 e7H_261 := by
  decide +kernel
theorem e7ca_261 : e7cert.CheckAt ⟨261, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_261
def e7Ct_262 : Fin 9 → Mat 9 := ![e7C_302, e7C_212, e7C_334, e7C_259, e7C_418, e7C_263, e7C_260, e7C_145, e7C_191]
def e7Kt_262 : Fin 9 → Fin 9 → ℕ := ![e7K_302, e7K_212, e7K_334, e7K_259, e7K_418, e7K_263, e7K_260, e7K_145, e7K_191]
theorem e7ok_262 : CheckData e7C_262 e7K_262 e7P_262 e7G_262 e7Ct_262 e7Kt_262 e7Q_262 e7H_262 := by
  decide +kernel
theorem e7ca_262 : e7cert.CheckAt ⟨262, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_262
def e7Ct_263 : Fin 9 → Mat 9 := ![e7C_171, e7C_168, e7C_262, e7C_167, e7C_419, e7C_146, e7C_168, e7C_262, e7C_146]
def e7Kt_263 : Fin 9 → Fin 9 → ℕ := ![e7K_171, e7K_168, e7K_262, e7K_167, e7K_419, e7K_146, e7K_168, e7K_262, e7K_146]
theorem e7ok_263 : CheckData e7C_263 e7K_263 e7P_263 e7G_263 e7Ct_263 e7Kt_263 e7Q_263 e7H_263 := by
  decide +kernel
theorem e7ca_263 : e7cert.CheckAt ⟨263, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_263
def e7Ct_264 : Fin 9 → Mat 9 := ![e7C_267, e7C_367, e7C_156, e7C_375, e7C_330, e7C_147, e7C_421, e7C_422, e7C_380]
def e7Kt_264 : Fin 9 → Fin 9 → ℕ := ![e7K_267, e7K_367, e7K_156, e7K_375, e7K_330, e7K_147, e7K_421, e7K_422, e7K_380]
theorem e7ok_264 : CheckData e7C_264 e7K_264 e7P_264 e7G_264 e7Ct_264 e7Kt_264 e7Q_264 e7H_264 := by
  decide +kernel
theorem e7ca_264 : e7cert.CheckAt ⟨264, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_264
def e7Ct_265 : Fin 9 → Mat 9 := ![e7C_149, e7C_358, e7C_157, e7C_209, e7C_193, e7C_423, e7C_147, e7C_424, e7C_211]
def e7Kt_265 : Fin 9 → Fin 9 → ℕ := ![e7K_149, e7K_358, e7K_157, e7K_209, e7K_193, e7K_423, e7K_147, e7K_424, e7K_211]
theorem e7ok_265 : CheckData e7C_265 e7K_265 e7P_265 e7G_265 e7Ct_265 e7Kt_265 e7Q_265 e7H_265 := by
  decide +kernel
theorem e7ca_265 : e7cert.CheckAt ⟨265, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_265
def e7Ct_266 : Fin 9 → Mat 9 := ![e7C_150, e7C_317, e7C_158, e7C_178, e7C_182, e7C_422, e7C_405, e7C_147, e7C_180]
def e7Kt_266 : Fin 9 → Fin 9 → ℕ := ![e7K_150, e7K_317, e7K_158, e7K_178, e7K_182, e7K_422, e7K_405, e7K_147, e7K_180]
theorem e7ok_266 : CheckData e7C_266 e7K_266 e7P_266 e7G_266 e7Ct_266 e7Kt_266 e7Q_266 e7H_266 := by
  decide +kernel
theorem e7ca_266 : e7cert.CheckAt ⟨266, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_266
def e7Ct_267 : Fin 9 → Mat 9 := ![e7C_148, e7C_368, e7C_159, e7C_363, e7C_273, e7C_264, e7C_289, e7C_425, e7C_426]
def e7Kt_267 : Fin 9 → Fin 9 → ℕ := ![e7K_148, e7K_368, e7K_159, e7K_363, e7K_273, e7K_264, e7K_289, e7K_425, e7K_426]
theorem e7ok_267 : CheckData e7C_267 e7K_267 e7P_267 e7G_267 e7Ct_267 e7Kt_267 e7Q_267 e7H_267 := by
  decide +kernel
theorem e7ca_267 : e7cert.CheckAt ⟨267, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_267
def e7Ct_268 : Fin 9 → Mat 9 := ![e7C_289, e7C_369, e7C_160, e7C_216, e7C_152, e7C_271, e7C_148, e7C_427, e7C_428]
def e7Kt_268 : Fin 9 → Fin 9 → ℕ := ![e7K_289, e7K_369, e7K_160, e7K_216, e7K_152, e7K_271, e7K_148, e7K_427, e7K_428]
theorem e7ok_268 : CheckData e7C_268 e7K_268 e7P_268 e7G_268 e7Ct_268 e7Kt_268 e7Q_268 e7H_268 := by
  decide +kernel
theorem e7ca_268 : e7cert.CheckAt ⟨268, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_268
def e7Ct_269 : Fin 9 → Mat 9 := ![e7C_425, e7C_288, e7C_161, e7C_184, e7C_153, e7C_150, e7C_429, e7C_148, e7C_430]
def e7Kt_269 : Fin 9 → Fin 9 → ℕ := ![e7K_425, e7K_288, e7K_161, e7K_184, e7K_153, e7K_150, e7K_429, e7K_148, e7K_430]
theorem e7ok_269 : CheckData e7C_269 e7K_269 e7P_269 e7G_269 e7Ct_269 e7Kt_269 e7Q_269 e7H_269 := by
  decide +kernel
theorem e7ca_269 : e7cert.CheckAt ⟨269, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_269
def e7Ct_270 : Fin 9 → Mat 9 := ![e7C_431, e7C_370, e7C_292, e7C_214, e7C_228, e7C_222, e7C_365, e7C_430, e7C_148]
def e7Kt_270 : Fin 9 → Fin 9 → ℕ := ![e7K_431, e7K_370, e7K_292, e7K_214, e7K_228, e7K_222, e7K_365, e7K_430, e7K_148]
theorem e7ok_270 : CheckData e7C_270 e7K_270 e7P_270 e7G_270 e7Ct_270 e7Kt_270 e7Q_270 e7H_270 := by
  decide +kernel
theorem e7ca_270 : e7cert.CheckAt ⟨270, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_270
def e7Ct_271 : Fin 9 → Mat 9 := ![e7C_432, e7C_340, e7C_163, e7C_213, e7C_154, e7C_149, e7C_268, e7C_433, e7C_434]
def e7Kt_271 : Fin 9 → Fin 9 → ℕ := ![e7K_432, e7K_340, e7K_163, e7K_213, e7K_154, e7K_149, e7K_268, e7K_433, e7K_434]
theorem e7ok_271 : CheckData e7C_271 e7K_271 e7P_271 e7G_271 e7Ct_271 e7Kt_271 e7Q_271 e7H_271 := by
  decide +kernel
theorem e7ca_271 : e7cert.CheckAt ⟨271, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_271
def e7Ct_272 : Fin 9 → Mat 9 := ![e7C_424, e7C_324, e7C_164, e7C_189, e7C_155, e7C_415, e7C_249, e7C_149, e7C_323]
def e7Kt_272 : Fin 9 → Fin 9 → ℕ := ![e7K_424, e7K_324, e7K_164, e7K_189, e7K_155, e7K_415, e7K_249, e7K_149, e7K_323]
theorem e7ok_272 : CheckData e7C_272 e7K_272 e7P_272 e7G_272 e7Ct_272 e7Kt_272 e7Q_272 e7H_272 := by
  decide +kernel
theorem e7ca_272 : e7cert.CheckAt ⟨272, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_272
def e7Ct_273 : Fin 9 → Mat 9 := ![e7C_267, e7C_343, e7C_165, e7C_396, e7C_151, e7C_330, e7C_225, e7C_435, e7C_370]
def e7Kt_273 : Fin 9 → Fin 9 → ℕ := ![e7K_267, e7K_343, e7K_165, e7K_396, e7K_151, e7K_330, e7K_225, e7K_435, e7K_370]
theorem e7ok_273 : CheckData e7C_273 e7K_273 e7P_273 e7G_273 e7Ct_273 e7Kt_273 e7Q_273 e7H_273 := by
  decide +kernel
theorem e7ca_273 : e7cert.CheckAt ⟨273, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_273
def e7Ct_274 : Fin 9 → Mat 9 := ![e7C_152, e7C_344, e7C_166, e7C_242, e7C_225, e7C_333, e7C_151, e7C_381, e7C_378]
def e7Kt_274 : Fin 9 → Fin 9 → ℕ := ![e7K_152, e7K_344, e7K_166, e7K_242, e7K_225, e7K_333, e7K_151, e7K_381, e7K_378]
theorem e7ok_274 : CheckData e7C_274 e7K_274 e7P_274 e7G_274 e7Ct_274 e7Kt_274 e7Q_274 e7H_274 := by
  decide +kernel
theorem e7ca_274 : e7cert.CheckAt ⟨274, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_274

theorem e7chunk10 : ∀ (i : ℕ) (h : i < 506), 250 ≤ i → i < 275 → e7cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e7ca_250, e7ca_251, e7ca_252, e7ca_253, e7ca_254, e7ca_255, e7ca_256, e7ca_257, e7ca_258, e7ca_259, e7ca_260, e7ca_261, e7ca_262, e7ca_263, e7ca_264, e7ca_265, e7ca_266, e7ca_267, e7ca_268, e7ca_269, e7ca_270, e7ca_271, e7ca_272, e7ca_273, e7ca_274]

end QuiverMutation.COQ3
