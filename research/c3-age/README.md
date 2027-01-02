# C3/48 · Mapa dos custos por idade até H104 e K104

Extensão experimental de #352. Verificação finita com Arb na HEX. O mapa usa a mesma fonte para propor e avaliar as colunas depois da décima. Por isso o experimento mede também o erro da ortogonalização. Não estabelece decaimento intrínseco por idade, um limite em ordem infinita ou uma nova prova Lean.

## Resultado

A execução histórica repetida em [cone208.txt](cone208.txt) terminou com 104 pivôs positivos em cada setor, índices intercalados 0 a 207, último limite inferior maior que 2,57 × 10⁻⁹²³. O cálculo separado dos mapas usou os mesmos parâmetros C3, cutoff 1200, expansão Gamma 1100, 8500 bits. O arquivo de momentos foi reconstruído byte a byte pelo módulo autocontido rebuild.py. Os 18 CSVs foram reproduzidos byte a byte na HEX.

![Envoltórias por idade](age.png)

Cada uma das três variantes tem 5.356 pares por setor. Nos dois setores, as extensões 11 a 104 com arredondamento decimal têm o maior custo na primeira direção em 94 de 94 casos. Sem arredondamento decimal adicional, as 94 comparações por setor são inconclusivas. Nas colunas quase ortogonais o cruzamento exato ideal seria zero. A ordem de grandeza da despesa muda quando mudamos a malha. A concentração dos custos perto da borda observada em 8 → 9 não é uma lei geral dedutível desta série.

| Setor | Soma dos máximos por idade até 104, aprox. | Máximo de Γ nas etapas 11–104, 35 casas | 50 casas |
|---|---:|---:|---:|
| H | 1,149923 × 10⁻⁷ | 1,087 × 10⁻⁷² | 1,108 × 10⁻¹⁰² |
| K | 2,470436 × 10⁻⁶ | 1,385 × 10⁻⁷⁵ | 1,388 × 10⁻¹⁰⁵ |

## Leitura e hipóteses

- H e K indicam os setores par e ímpar. Os sufixos 35 e 50 designam casas decimais absolutas nos coeficientes normalizados das novas colunas. O sufixo 0 indica pontos médios diádicos sem arredondamento decimal adicional. Não são três fontes independentes.
- Nos arquivos H35.csv etc., as posições começam em 1. Para i < n, age = n − i, cross = Gᵢₙ, C = Gₙₙ − m e cost = Gᵢₙ²/(wᵢ C). A forma Hankel é avaliada com intervalos completos. O custo usa o cruzamento C3, distinto do majorante de caixas theta do #352. O produto intervalar pode incluir valores negativos quando o cruzamento inclui zero. Para os testes de orçamento usamos o extremo absoluto superior.
- Os arquivos -steps.csv apresentam a soma Γ, as frações das últimas duas e três posições, o índice do maior custo quando separado dos demais e a soma acumulada dos máximos por idade. Os arquivos -ages.csv dão F₁₀₄(k) = maxₙ sup |cost(n−k,n)|. Testamos Σ F₁₀₄ < 3/40 em cada execução. Os intervalos impressos são arredondados depois dos testes.
- prefix.py adapta ten_diagnostic.py do #351. As nove primeiras colunas são históricas. A décima usa somente o centro theta para escolher a coluna, escalas 10³¹ em H e 10³² em K, sem hipótese de inclusão em caixas encolhidas. As demais são propostas pela recorrência de três termos sobre pontos médios C3 em uma base auxiliar desde a ordem zero. Só as colunas a partir da 11ª são inseridas na base histórica. O sinal é testado novamente na forma intervalar. Os graus crescem e a diagonal da transformação é verificada como não nula.
- Os pisos são 0,3801 e 0,1001. Antes da ordem 9 recalculamos as reservas por dominância diagonal de cada prefixo. Para 8 → 9 e 9 → 10 usamos os saldos históricos e o plano protegido do #350, verificando a suficiência por linhas diretamente na C3. Da extensão 9 → 10 em diante, propagamos os saldos pela regra #352 com r=1/2, b=2/5, aᵢ=1/(4i(i+1)), e=2^(-n-9). Os gastos são arredondados para cima e as reservas para baixo. Os primeiros prefixos constituem verificações separadas.
- A queda ao trocar de base não pode ser usada como projeção para n > 104. Para separar idealmente o efeito da fonte do efeito de arredondamento, a próxima comparação deve escolher as colunas por uma referência independente da leitura completada e manter a mesma transformação ao variar o retorno.

## Reprodução

Em Linux, Python 3.12.12 e python-flint 0.8.0, execute na pasta

    bash check.sh
    MPLBACKEND=Agg python3 plot.py

O gráfico usa matplotlib. O script verifica o hash dos momentos e compara os CSVs. O log do cone é uma verificação paralela histórica e não é regenerado pelo script. Na HEX, em geometry-of-numbers/research/tfvd-bezout-schur-residual, o comando foi

    python3 certify_c3_cone_probe.py --cutoff 1200 --directions 208 --order 1100 --precision 8500

Proveniência local dos módulos históricos usados para reconstruir a fonte e comparar o log (SHA-256)

    544c1a04d0ea912029baa6b211c3049cac4a3187deda9d458234f7542b665d13  certify_c3_cone_probe.py
    759cea7924299ec75ba1b07f1d4b224129a940721ed07861af01c713feeee9fc  certify_c3_gamma_tail.py
    c6847f885c3d7512535e79df60c75ff213126f321f3c099ab569e6bfa0ba403f  certify_native_ninth.py
