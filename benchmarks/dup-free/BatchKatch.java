import java.io.*;
/** One process, many batches. Upstream cache clearing remains inside KatchBenchmark. */
public class BatchKatch {
    public static void main(String[] args) throws Exception {
        var input = new BufferedReader(new InputStreamReader(System.in));
        for (String line; (line=input.readLine())!=null;) {
            String[] request=line.split("\t",2);
            nkpl.KatchBenchmark.main(new String[]{request[0],request[1]});
            System.out.println("END");
            System.out.flush();
        }
    }
}
