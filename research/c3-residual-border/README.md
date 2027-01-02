# C3 – certificado de bordo por resíduo a posteriori

Sobre #355. A janela de três direções não fornece uma cota do custo
omitido. Aqui mantemos todo o bloco restante e certificamos seu custo
sem reconstruir a solução ótima ou efetuar sua eliminação completa.

## Cota do custo restante

Após consumir m direções, escreva A para a forma do prefixo ainda não
consumido (complemento de Schur), r para o resíduo nesse complemento,
E_m para a energia restante. Seja W=diag(w_i)>0 uma minoração
independente de A, obtida por dominância diagonal na referência de
prefixo reutilizável. O #349 já fornece o teorema row_reserve.
Para qualquer correção provisória y, definimos

    q(y) = 2 r^T y - y^T A y
    e(y) = r - A y
    B_m(y) = q(y) + Σ e_i(y)^2/w_i.

Com A >= W, para qualquer x:

    q(x) = q(y) + 2 e(y)^T (x-y) - (x-y)^T A (x-y)
         <= q(y) + Σ e_i(y)^2/w_i.

Em particular, q(y) <= r^T A^-1 r <= B_m(y).
Logo E_m - B_m(y)>0 certifica a extensão. A desigualdade superior
vale para todos os x sem inversa ou hipótese sobre o pivô novo.
Não se descartam as direções distantes: o envelope inclui todas.
O caso y=0 recupera a cota diagonal do resíduo inteiro.

O custo verdadeiro ainda é o somatório residual Green do #355, pois
a eliminação de m linhas de uma base triangular por graus retira
a mesma subestrutura dos m primeiros graus. O método de bordo não
precisa calcular essa soma termo a termo na base ortogonal exata.

## Correção provisória, não solução ótima

Usamos uma iteração diagonal Jacobi com D=diag(A):

    y' = y + D^-1 e
    e' = -(A-D) D^-1 e
    q(y+d)-q(y) = 2 e^T d - d^T A d.

Se |e_i| <= M D_ii e Σ_{j!=i}|A_ij| <= rho D_ii, então
|e'_i| <= rho M D_ii. O envelope de custo correspondente contrai
por rho². Esta é uma propriedade da iteração exata; o experimento
usa pontos médios arredondados e recalcula seu resíduo rigorosamente.
Não pressupomos que todas as cotas efetivas decresçam monotonicamente
nem que rho fique uniformemente pequeno em dimensão arbitrária.

Border.lean prova gain_step, upper, certify, lower, residual_split,
row_contract, energy_envelope e state_residual. As hipóteses de coercividade continuam
explícitas. O certificado de dominância diagonal é a ferramenta
já formalizada no #349. Não há nova formalização das inclusões Arb.

## Fonte e teste

Python-flint 0.8.0, 3600 bits, mesmos quatro cortes e três variantes
de coluna congelada do #355. A cauda vem do reendereçamento do #354.
A referência da coluna P usa só a cabeça. A referência reutilizável
do prefixo, por sua vez, é escolhida com os pontos médios da fonte
completada, com graus até 30 (N=32). Para o passo n, apenas os graus
estritamente menores que n−1 são usados; nenhum pivô novo é usado
para construir o bloco A relevante. O código modifica flow.py
somente para permitir importação e limitar o número de colunas.

Testamos arredondamento dos coeficientes normalizados dessa referência
do prefixo em 12, 24 e 35 casas decimais ABSOLUTAS; a precisão da
fonte e a precisão da avaliação intervalar permanecem altas.
O certificado exige as margens por linhas calculadas da matriz A,
não supõe que as colunas arredondadas sejam exatamente ortogonais.
O resíduo é contraído separadamente com cabeça e retorno; a soma
é feita ANTES dos produtos e da avaliação quadrática. Se consumimos
m>0, transportamos ambos com as mesmas operações de eliminação;
a energia é atualizada pelo quadrado da soma.
A matriz LDL da fonte histórica é referência de conferência, não
é usada no orçamento, na escolha de y ou na decisão de parada.

Testamos m=0 e m=floor((n−1)/2) para as ordens 2..32. Há 744
casos de coluna congelada, 720 com m>0 distinto de 0; três referências
de prefixo produzem 4392 testes, todos certificados. São os mesmos
casos materiais do #355 (não 4392 novos pivôs independentes).

| Casas do prefixo | m=0, sem correção | m=0, máximo de correções provisórias | m>0, sem correção | m>0, máximo |
|--:|--:|--:|--:|--:|
| 12 | 399/744 | 3 | 717/720 | 1 |
| 24 | 471/744 | 1 | 720/720 | 0 |
| 35 | 531/744 | 1 | 720/720 | 0 |

A política usa no máximo oito atualizações antes de declarar
inconclusivo. A escolha da metade e as três precisões são
experimentais, não otimizadas. A cota do bordo exige a referência
reutilizável e o vetor inteiro do resíduo; não é um algoritmo de
memória constante nem um certificado oriundo apenas de dois números
de bordo. As correções y são vetores provisórios, não é calculada a
solução ótima nem reconstruído o polinômio corrigido para produzir
o certificado. Nenhuma economia de tempo/RAM foi medida nesta rodada.

### A exceção que derrubou a janela

M=512, H, n=31, 50 casas na direção congelada, referência de prefixo
de 12 casas, m=0. O controle LDL é aproximadamente 6,00527277e−63.

| Iteração | Orçamento de erro Σ e²/w | Limite inferior do pivô |
|--:|--:|--:|
| 0 | 1,34149e−1 | −2,21217e−15 |
| 1 | 2,55937e−29 | −2,39362e−41 |
| 2 | 1,03720e−54 | +6,00522031e−63 |

A última cota inferior representa 99,999126% do pivô de referência.
A incerteza do custo remanescente ainda é maior que o pivô, mas o
limite é útil pela leitura assinada conjunta q(y)+Σ e²/w.
A janela localizada de #355 capturou apenas ~0,495% do custo nesse caso.

## Estado conservativo sem armazenar as correções

A segunda versão usa exatamente as mesmas referências, mas mantém
apenas o resíduo atual e o ganho acumulado, além da ação A, D e W fixa:

    d = D^-1 e   (escolhido como ponto médio)
    q' = q + 2 e^T d - d^T A d
    e' = e - A d
    B' = q' + Σ e_i'^2/w_i.

A identidade state_residual prova a atualização do funcional residual;
gain_step prova a atualização da energia. Não é necessário conservar
y, nem o vetor r inicial, nem a sequência dos d anteriores para dar
continuidade ao certificado. Em aritmética intervalar, as operações
atualizam inclusões, não supõem que o resíduo seja pontual. As operações
de preparação e a matriz de controle LDL continuam separadas.

Com RESIDUAL_STATE=1, o laboratório executou os 4392 testes novamente.
Todos certificados, mesmas contagens de iterações e mesmos limites
inferiores impressos (16 algarismos) em **4392/4392** comparações.
Os arquivos state-border.csv e state-iterations.csv guardam essa rota.
O estado adaptativo não tem tamanho constante: e ainda tem o tamanho
do complemento e A é uma matriz reutilizável. A independência do
cutoff só garante o mesmo objeto completado, não garante uma cota
de complexidade nem a invariância do precondicionador.

## Próxima questão

Para uma parada realmente barata em profundidade arbitrária, precisamos
de uma representação comprimida e certificada da ação do prefixo
reutilizável e de sua margem/coercividade. Em particular a independência
do cutoff possibilita melhorar o resíduo material sem alterar a
referência; falta controlar a distribuição do erro de precondição
e a capacidade do resumo de bordos ao crescer a ordem. Não afirmamos
positividade geral, nem identificação individual dos produtos
polarizados com os canais Bézout nativos da TFVD.

## Reprodução

    bash check.sh CAMINHO_CSA
    bash reproduce.sh ARQUIVO_MOMENTOS_353

A referência histórica tem o SHA-256 do #353, checado pelo flow.py.
Os limites e as decisões Arb antecedem a impressão arredondada das
tabelas. Ver border.csv (resultado final), iterations.csv (trajetória) e os
CSV da variante state. A reprodução executa ambas as variantes.
A auditoria Lean utiliza 4.32.0 e dependências compiladas do CSA.
